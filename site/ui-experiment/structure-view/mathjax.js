MathJax = {
  output: { font: "mathjax-bonum", displayOverflow: "overflow" },
  tex: {
    inlineMath: [["\\(", "\\)"]],
    displayMath: [["\\[", "\\]"]],
    macros: {
      "Tuple": [
            "\\left\\langle #1 \\right\\rangle",
            1
      ],
      "Classpair": [
            "\\langle\\!\\langle #1 \\rangle\\!\\rangle",
            1
      ],
      "Class": [
            "\\left\\{ #1 \\right\\}",
            1
      ],
      "IsElement": "\\mathfrak{M}",
      "Universe": "\\mathbf{U}",
      "Power": [
            "\\mathcal{P}(#1)",
            1
      ],
      "VonNeumann": "\\mathbf{V}",
      "Card": [
            "\\left| #1 \\right|",
            1
      ],
      "Successor": "\\mathfrak{s}",
      "Dom": "\\operatorname{dom}",
      "Ran": "\\operatorname{ran}",
      "Seg": "\\mathrm{seg}",
      "Eqclass": [
            "[#1]_{#2}",
            2
      ],
      "Embedto": "\\hookrightarrow",
      "Equipotent": "\\sim_e",
      "Ordinals": "\\mathscr{O}",
      "String": [
            "\\text{``} {#1} \\text{''}",
            1
      ],
      "StringAdd": "{^\\frown}",
      "StringOf": [
            "\\underbracket{#1}",
            1
      ],
      "Inference": [
            "\\dfrac{#1}{#2}",
            2
      ],
      "Name": [
            "\\underline{#1}",
            1
      ],
      "Godel": [
            "\\ulcorner #1 \\urcorner",
            1
      ],
      "Shift": [
            "{\\uparrow}_{#1}^{#2}\\left( #3 \\right)",
            3
      ],
      "Robinson": "\\mathbf{Q}",
      "PA": "\\mathrm{PA}",
      "MK": "\\mathrm{MK}",
      "PR": "\\mathrm{PR}",
      "ZF": "\\mathrm{ZF}",
      "ZFC": "\\mathrm{ZFC}",
      "NBG": "\\mathrm{NBG}",
      "LogicSymbolClass": "\\mathrm{Log}",
      "VariableSymbolClass": "\\mathrm{Var}",
      "FunctionSymbolClass": "\\mathrm{Fun}",
      "PredicateSymbolClass": "\\mathrm{Pred}",
      "ConstantSymbolClass": "\\mathrm{Const}",
      "TermClass": "\\mathrm{Term}",
      "FormulaClass": "\\mathrm{Frm}",
      "SatisfactionClass": "\\mathrm{Sat}",
      "LukasiewiczTheoremClass": "\\mathrm{Luk}",
      "LogicalAxiomClass": "\\mathrm{Lax}",
      "ModusPonensClass": "\\mathrm{MP}",
      "GeneralizationClass": "\\mathrm{Gen}",
      "TautologyClass": "\\mathrm{Taut}",
      "emptyset": "\\varnothing"
    }
  },
  startup: {
    pageReady() {
      const restore = window.mklibPrepare ? window.mklibPrepare() : null;
      return MathJax.startup.defaultPageReady().then(() => {
        if (restore) restore();
        document.documentElement.classList.remove("typesetting");
      });
    }
  }
};
