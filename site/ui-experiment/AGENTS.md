# UI experiments

Each experiment is a directory in this folder. The decision of an experiment is the file `decision.md` in that directory. The filename is the same for every experiment, and only the directory changes.

An agent that records the outcome of an experiment writes `decision.md`. An agent that needs the outcome reads that file. The other files in the directory are the trial.

When the demos of an experiment are HTML pages, the directory holds `index.html`, and that page links each of those demos. An experiment whose demos are not HTML has no index page.

This folder holds `index.html` at its root. That page links the `index.html` of each experiment that has one. When an experiment gains or loses its index page, the root page is brought into line with that set.
