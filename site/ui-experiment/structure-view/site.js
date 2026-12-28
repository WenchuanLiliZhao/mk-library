/* Structure view. The behaviour of every page in this directory.

   The folds of the parts, the card of a link, the search, the filter of the
   statements, and the keys. A page is readable without this file: the parts
   fold by themselves, and every link leads to its node. */

(function () {
  "use strict";

  var doc = document;
  var root = doc.documentElement.dataset.root || "";
  var lib = window.MKLIB || { order: [], nodes: {} };

  function passage(markup) {
    return markup.split("@@ROOT@@").join(root);
  }

  function href(slug) {
    return root + "nodes/" + encodeURIComponent(slug) + ".html";
  }

  function escape(text) {
    return text.replace(/[&<>"]/g, function (ch) {
      return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[ch];
    });
  }

  /* The form in which a name is compared. `build.py` has the same two functions. */

  function fold(text) {
    return text
      .toLowerCase()
      .normalize("NFKD")
      .replace(/[\u0300-\u036f]/g, "")
      .replace(/[\u2010-\u2015]/g, "-")
      .replace(/[\u2018\u2019]/g, "'")
      .split(/\s+/)
      .filter(Boolean)
      .join(" ");
  }

  function stem(text) {
    return fold(text)
      .split(" ")
      .map(function (word) {
        if (word.length > 4 && /ies$/.test(word)) return word.slice(0, -3) + "y";
        if (/(sses|xes|ches|shes)$/.test(word)) return word.slice(0, -2);
        if (word.length > 3 && /s$/.test(word) && !/ss$/.test(word)) return word.slice(0, -1);
        return word;
      })
      .join(" ");
  }

  /* Formulas. One request is set at a time. */

  var setting = Promise.resolve();

  function typeset(element) {
    setting = setting
      .then(function () {
        if (!window.MathJax || !MathJax.startup) return null;
        return MathJax.startup.promise.then(function () {
          return MathJax.typesetPromise([element]);
        });
      })
      .catch(function () {});
    return setting;
  }

  function clear(element) {
    if (window.MathJax && MathJax.typesetClear) MathJax.typesetClear([element]);
  }

  /* The folds. A reader who opens or closes a part changes that part on every
     node, so that a reader of statements only need not close each proof. */

  var memory = {
    get: function (key) {
      try { return localStorage.getItem(key); } catch (error) { return null; }
    },
    set: function (key, value) {
      try { localStorage.setItem(key, value); } catch (error) { /* The choice lasts for this page. */ }
    }
  };

  var parts = Array.prototype.slice.call(doc.querySelectorAll("details.part"));

  parts.forEach(function (part) {
    var key = "mklib.part." + part.dataset.part;
    var saved = memory.get(key);
    var byReader = false;
    if (saved) part.open = saved === "open";
    part.querySelector("summary").addEventListener("click", function () { byReader = true; });
    part.addEventListener("toggle", function () {
      if (!byReader) return;
      byReader = false;
      memory.set(key, part.open ? "open" : "closed");
    });
  });

  function openTarget() {
    var target = location.hash.length > 1 && doc.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (target && target.tagName === "DETAILS") target.open = true;
  }

  openTarget();
  addEventListener("hashchange", openTarget);

  function folds() {
    return Array.prototype.slice.call(doc.querySelectorAll("details.part, details.full"));
  }

  function openAll() {
    var state = folds().map(function (fold) { return [fold, fold.open]; });
    state.forEach(function (pair) { pair[0].open = true; });
    return function () {
      state.forEach(function (pair) { pair[0].open = pair[1]; });
    };
  }

  /* A formula is measured against the text beside it, and a closed part has no
     text to measure. The parts are therefore open while the page is set, which
     happens before the column is shown. */
  window.mklibPrepare = openAll;

  var afterPrint = null;
  addEventListener("beforeprint", function () { afterPrint = openAll(); });
  addEventListener("afterprint", function () {
    if (afterPrint) afterPrint();
    afterPrint = null;
  });

  /* The card of a link. It shows the statement of the node that the link names.
     When the words of the link are a term that the statement or the convention
     sets in italics, the card marks that term. */

  var card = doc.createElement("div");
  card.className = "card";
  card.hidden = true;
  card.setAttribute("aria-hidden", "true");
  doc.body.appendChild(card);

  var shown = null;
  var timer = 0;
  var canHover = matchMedia("(hover: hover)").matches;

  function findTerm(scope, wanted) {
    var terms = Array.prototype.slice.call(scope.querySelectorAll("em"));
    var exact = terms.filter(function (term) { return stem(term.textContent) === wanted; });
    if (exact.length) return exact[0];
    return terms.filter(function (term) { return stem(term.textContent).indexOf(wanted + " ") === 0; })[0] || null;
  }

  function fill(box, slug, words) {
    var node = lib.nodes[slug];
    var wanted = stem(words);
    var markup = '<div class="passage">' + passage(node.st) + "</div>";
    var item = null;
    if (node.ct) {
      if (wanted in node.ct) item = node.ct[wanted];
      else {
        Object.keys(node.ct).some(function (term) {
          if (term.indexOf(wanted + " ") !== 0) return false;
          item = node.ct[term];
          return true;
        });
      }
    }
    box.innerHTML = markup;
    var hit = findTerm(box, wanted);
    if (!hit && item !== null) {
      var extra = doc.createElement("div");
      extra.className = "passage";
      extra.innerHTML = '<p class="card-sub">Convention</p>' + passage(node.cv[item]);
      box.appendChild(extra);
      hit = findTerm(extra, wanted);
    }
    if (hit) hit.classList.add("hit");
    return hit;
  }

  function place(link, x) {
    var boxes = Array.prototype.slice.call(link.getClientRects());
    if (!boxes.length) return;
    var box = boxes[0];
    if (x !== null) {
      boxes.forEach(function (candidate) {
        if (x >= candidate.left && x <= candidate.right) box = candidate;
      });
    }
    var width = card.offsetWidth;
    var height = card.offsetHeight;
    var view = doc.documentElement.clientWidth;
    var left = Math.max(16, Math.min(box.left - 18, view - width - 16));
    var below = innerHeight - box.bottom;
    var top = below < height + 20 && box.top > below ? box.top - height - 8 : box.bottom + 8;
    card.style.left = left + scrollX + "px";
    card.style.top = Math.max(8, top) + scrollY + "px";
  }

  function show(link, x) {
    var slug = link.dataset.node;
    var node = lib.nodes[slug];
    if (!node || shown === link) return;
    hide();
    shown = link;
    card.innerHTML =
      '<p class="card-head"><a href="' + href(slug) + '">' + escape(node.t) + "</a>" +
      '<span class="kind">' + escape(node.k) + "</span></p><div></div>";
    var hit = fill(card.lastChild, slug, link.textContent);
    /* The card is for the pointer. The keys go to the link itself. */
    Array.prototype.forEach.call(card.querySelectorAll("a"), function (inner) { inner.tabIndex = -1; });
    card.hidden = false;
    card.classList.add("setting");
    card.scrollTop = 0;
    place(link, x);
    typeset(card).then(function () {
      if (shown !== link) return;
      place(link, x);
      if (hit) card.scrollTop = Math.max(0, hit.offsetTop - card.clientHeight / 2);
      card.classList.remove("setting");
    });
  }

  function hide() {
    clearTimeout(timer);
    if (!shown) return;
    shown = null;
    clear(card);
    card.hidden = true;
    card.innerHTML = "";
  }

  function linkOf(target) {
    var link = target.closest && target.closest("a.wl[data-node]");
    if (!link || link.closest(".card") || link.closest("dialog")) return null;
    return link;
  }

  if (canHover) {
    doc.addEventListener("mouseover", function (event) {
      var link = linkOf(event.target);
      if (link) {
        clearTimeout(timer);
        if (link !== shown) {
          var x = event.clientX;
          timer = setTimeout(function () { show(link, x); }, shown ? 120 : 320);
        }
      } else if (card.contains(event.target)) {
        clearTimeout(timer);
      }
    });

    doc.addEventListener("mouseout", function (event) {
      var from = linkOf(event.target) || (card.contains(event.target) ? card : null);
      if (!from) return;
      var to = event.relatedTarget;
      if (to && (card.contains(to) || (shown && shown.contains(to)))) return;
      clearTimeout(timer);
      timer = setTimeout(hide, 220);
    });
  }

  doc.addEventListener("focusin", function (event) {
    var link = linkOf(event.target);
    if (link && link.matches(":focus-visible")) show(link, null);
    else if (!card.contains(event.target)) hide();
  });

  addEventListener("resize", hide);
  addEventListener("pagehide", hide);

  /* The search. It reads the titles and the other names of the nodes, and it
     shows the statement of the node that is marked in the list. */

  var dialog = null;
  var input, list, note, display;
  var found = [];
  var marked = -1;
  var showTimer = 0;

  function rank(query) {
    var wanted = fold(query);
    if (!wanted) return [];
    var words = wanted.split(" ");
    var out = [];
    lib.order.forEach(function (slug, place) {
      var node = lib.nodes[slug];
      var best = null;
      node.a.forEach(function (name) {
        var score;
        if (name === wanted) score = 0;
        else if (name.indexOf(wanted) === 0) score = 1;
        else if (words.every(function (word) { return (" " + name).indexOf(" " + word) >= 0; })) score = 2;
        else if (words.every(function (word) { return name.indexOf(word) >= 0; })) score = 3;
        else return;
        if (!best || score < best.score || (score === best.score && name.length < best.name.length)) {
          best = { score: score, name: name };
        }
      });
      if (best) out.push({ slug: slug, node: node, score: best.score, name: best.name, place: place });
    });
    out.sort(function (a, b) { return a.score - b.score || a.place - b.place; });
    return out.slice(0, 8);
  }

  function mark(index) {
    marked = index;
    Array.prototype.forEach.call(list.children, function (row, i) {
      row.setAttribute("aria-selected", i === index ? "true" : "false");
    });
    var row = list.children[index];
    if (row) {
      input.setAttribute("aria-activedescendant", row.id);
      row.scrollIntoView({ block: "nearest" });
    } else {
      input.removeAttribute("aria-activedescendant");
    }
    clearTimeout(showTimer);
    showTimer = setTimeout(showMarked, 90);
  }

  function showMarked() {
    var result = found[marked];
    clear(display);
    if (!result) {
      display.hidden = true;
      display.innerHTML = "";
      return;
    }
    var hit = fill(display, result.slug, result.name);
    display.hidden = false;
    display.classList.add("setting");
    display.scrollTop = 0;
    typeset(display).then(function () {
      if (found[marked] !== result) return;
      if (hit) display.scrollTop = Math.max(0, hit.offsetTop - display.offsetTop - display.clientHeight / 2);
      display.classList.remove("setting");
    });
  }

  function refresh() {
    found = rank(input.value);
    list.innerHTML = found
      .map(function (result, i) {
        var as = stem(result.name) === stem(result.node.t) ? "" : '<span class="as"> — ' + escape(result.name) + "</span>";
        return (
          '<li role="option" id="search-' + i + '">' +
          '<a href="' + href(result.slug) + '" tabindex="-1"><span>' + escape(result.node.t) + as + "</span>" +
          '<span class="kind">' + escape(result.node.k === "Opening" ? "" : result.node.k) + "</span></a></li>"
        );
      })
      .join("");
    if (!input.value.trim()) {
      note.textContent = "A node is found by its title or by any name it defines, as “domain” or “one-to-one correspondence”.";
      note.hidden = false;
    } else if (!found.length) {
      note.textContent = "No node has this name.";
      note.hidden = false;
    } else {
      note.hidden = true;
    }
    mark(found.length ? 0 : -1);
  }

  function build() {
    dialog = doc.createElement("dialog");
    dialog.className = "search";
    dialog.setAttribute("aria-label", "Search");
    dialog.innerHTML =
      '<input type="search" placeholder="Search the library" autocomplete="off" spellcheck="false" ' +
      'role="combobox" aria-expanded="true" aria-controls="search-list" aria-autocomplete="list">' +
      '<ul class="search-list" id="search-list" role="listbox" aria-label="Nodes"></ul>' +
      '<p class="search-note"></p><div class="search-show" hidden></div>';
    doc.body.appendChild(dialog);
    input = dialog.querySelector("input");
    list = dialog.querySelector("ul");
    note = dialog.querySelector(".search-note");
    display = dialog.querySelector(".search-show");

    input.addEventListener("input", refresh);
    input.addEventListener("keydown", function (event) {
      if (event.key === "ArrowDown" || event.key === "ArrowUp") {
        event.preventDefault();
        if (!found.length) return;
        var step = event.key === "ArrowDown" ? 1 : -1;
        mark((marked + step + found.length) % found.length);
      } else if (event.key === "Enter") {
        event.preventDefault();
        if (found[marked]) location.href = href(found[marked].slug);
      }
    });
    list.addEventListener("mousemove", function (event) {
      var row = event.target.closest("li");
      var index = Array.prototype.indexOf.call(list.children, row);
      if (index >= 0 && index !== marked) mark(index);
    });
    dialog.addEventListener("click", function (event) {
      if (event.target === dialog) dialog.close();
    });
  }

  function openSearch() {
    if (typeof HTMLDialogElement === "undefined") return;
    if (!dialog) build();
    if (dialog.open) return;
    hide();
    input.value = "";
    dialog.showModal();
    refresh();
    input.focus();
  }

  Array.prototype.forEach.call(doc.querySelectorAll("[data-search]"), function (button) {
    button.addEventListener("click", openSearch);
  });

  /* The filter of the statements. The kind is read from the fragment of the address. */

  var filter = doc.querySelector(".filter");
  if (filter) {
    var kinds = { "#axioms": "axiom", "#definitions": "definition", "#theorems": "theorem" };
    var applyFilter = function () {
      var kind = kinds[location.hash] || "";
      doc.body.dataset.show = kind;
      Array.prototype.forEach.call(filter.querySelectorAll("a"), function (choice) {
        var current = choice.getAttribute("href") === (kind ? location.hash : "#all");
        if (current) choice.setAttribute("aria-current", "true");
        else choice.removeAttribute("aria-current");
      });
    };
    addEventListener("hashchange", applyFilter);
    applyFilter();
  }

  /* The keys. A slash opens the search, and the two arrows turn the page. */

  doc.addEventListener("keydown", function (event) {
    var target = event.target;
    var typing = /^(INPUT|TEXTAREA|SELECT)$/.test(target.tagName) || target.isContentEditable;
    var command = event.metaKey || event.ctrlKey;
    if ((event.key === "/" && !typing && !command && !event.altKey) || (command && event.key.toLowerCase() === "k")) {
      event.preventDefault();
      openSearch();
      return;
    }
    if (event.key === "Escape") hide();
    if (typing || command || event.altKey || event.shiftKey) return;
    if (dialog && dialog.open) return;
    if (target.closest && target.closest("pre, mjx-container")) return;
    var turn = event.key === "ArrowLeft" ? "prev" : event.key === "ArrowRight" ? "next" : "";
    var link = turn && doc.querySelector('.turn a[rel="' + turn + '"]');
    if (link) location.href = link.href;
  });
})();
