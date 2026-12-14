MathJax = {
  output: { font: "mathjax-bonum", displayOverflow: "overflow" },
  tex: {
    inlineMath: [["\\(", "\\)"]],
    displayMath: [["\\[", "\\]"]],
    macros: {
      Ran: "\\operatorname{ran}",
      Tuple: ["\\left\\langle #1 \\right\\rangle", 1]
    }
  },
  startup: {
    pageReady() {
      return MathJax.startup.defaultPageReady().then(() => {
        if (typeof measureFaces === "function") measureFaces();
      });
    }
  }
};
