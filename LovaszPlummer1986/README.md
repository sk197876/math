# Lovász and Plummer, *Matching Theory* (1986)

[HallMatching.v](theories/HallMatching.v) formalises the marriage
theorem, Theorem 1.1.3, pp. 5–6. It follows the Halmos–Vaughan
induction in the book. With strict inequality on every nonempty proper
subset of the left side, delete one adjacent pair and extend the
smaller matching. With equality on a proper subset, find and join
matchings on the two subgraphs. An option-valued map represents the
matching and permits an empty right side. The one-vertex case uses the
same deletion step as the other strict cases. [Book scan](https://real-eod.mtak.hu/12259/).
