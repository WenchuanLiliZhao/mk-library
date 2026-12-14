MathJax = {
  output: { font: "mathjax-bonum", displayOverflow: "overflow" },
  tex: {
    inlineMath: [["\\(", "\\)"]],
    displayMath: [["\\[", "\\]"]],
    macros: {
      Class: ["\\left\\{ #1 \\right\\}", 1],
      Ran: "\\operatorname{ran}",
      Tuple: ["\\left\\langle #1 \\right\\rangle", 1],
      Embedto: "\\hookrightarrow",
      Equipotent: "\\sim"
    }
  }
};
