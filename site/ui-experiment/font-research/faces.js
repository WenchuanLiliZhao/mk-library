const probes = {
  serif: { family: "", asc: ["G", "d", "l"], mid: ["x"], desc: ["g", "p", "q", "y"] },
  sans: { family: "", asc: ["G", "d", "l"], mid: ["x"], desc: ["g", "p", "q", "y"] },
  math: {
    family: "MJX-GB-N",
    asc: ["\u{1D43A}", "\u{1D451}", "\u{1D459}"],
    mid: ["\u{1D465}"],
    desc: ["\u{1D454}", "\u{1D45D}", "\u{1D45E}", "\u{1D466}"]
  }
};

const canvas = document.createElement("canvas");
const ctx = canvas.getContext("2d");

function extreme(chars, key) {
  let n = 0;
  chars.forEach((ch) => {
    const v = ctx.measureText(ch)[key] || 0;
    if (v > n) n = v;
  });
  return n;
}

function metrics(face) {
  const sample = face.querySelector(".sample");
  const set = probes[face.getAttribute("data-face")];
  const computed = getComputedStyle(sample);
  ctx.font = `${computed.fontStyle} ${computed.fontWeight} ${computed.fontSize} ${set.family || computed.fontFamily}`;
  const asc = extreme(set.asc, "actualBoundingBoxAscent");
  let mid = extreme(set.mid, "actualBoundingBoxAscent");
  const desc = extreme(set.desc, "actualBoundingBoxDescent");
  if (mid > asc) mid = asc;
  return { asc, mid, desc };
}

function measureFaces() {
  const row = document.getElementById("row");
  if (!row) return;
  const serif = row.querySelector('[data-face="serif"]');
  row.querySelectorAll(".sample").forEach((sample) => { sample.style.transform = ""; });
  const base = serif.querySelector(".probe").getBoundingClientRect().top;
  row.querySelectorAll("[data-face]").forEach((face) => {
    if (face.getAttribute("data-face") === "serif") return;
    const probe = face.querySelector(".probe");
    const dy = base - probe.getBoundingClientRect().top;
    face.querySelector(".sample").style.transform = `translateY(${dy}px)`;
  });

  const rowRect = row.getBoundingClientRect();
  const origin = serif.querySelector(".probe").getBoundingClientRect().top - rowRect.top;
  const samples = row.querySelectorAll(".sample");
  const first = samples[0].getBoundingClientRect();
  const last = samples[samples.length - 1].getBoundingClientRect();
  const serifBox = metrics(serif);
  row.style.setProperty("--baseline", `${origin}px`);
  row.style.setProperty("--asc", `${origin - serifBox.asc}px`);
  row.style.setProperty("--mean", `${origin - serifBox.mid}px`);
  row.style.setProperty("--desc", `${origin + serifBox.desc}px`);
  row.style.setProperty("--left", `${first.left - rowRect.left}px`);
  row.style.setProperty("--right", `${rowRect.right - last.right}px`);

  row.querySelectorAll("[data-face]").forEach((face) => {
    const box = face === serif ? serifBox : metrics(face);
    face.querySelector(".nums").textContent =
      `ascender ${box.asc.toFixed(1)} · middle ${box.mid.toFixed(1)} · descender ${box.desc.toFixed(1)}`;
  });
}

document.fonts.addEventListener("loadingdone", measureFaces);
window.addEventListener("resize", measureFaces);
