(** Supporting lower and upper limits of sequences of extended real
    numbers, Federer 2.3.2: the lower limit is at least l if and only if
    every real c < l is eventually exceeded, and dually for the upper
    limit.  These characterisations serve the liminf and limsup in Allard
    2.6(2)(c) and (d), printed p. 425, blueprint al:2.6(2)(a). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype sequences lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section ExtendedLimits.
Variable R : realType.
Implicit Types (u : (\bar R)^nat).

(** Source for [ereal_le_real_approx]: supporting density of the real
    numbers in the extended real line: l <= L whenever every real c < l
    satisfies c <= L. *)
Lemma ereal_le_real_approx (l L : \bar R) :
  (forall c : R, c%:E < l -> c%:E <= L) -> l <= L.
Proof.
move=> hc; rewrite leNgt; apply/negP=> hLl.
case: l hLl hc=> [r| |] hLl hc; case: L hLl hc=> [s| |] hLl hc //.
- rewrite lte_fin in hLl.
  have h1 : ((s + r) / 2)%:E < r%:E by rewrite lte_fin; lra.
  have := hc _ h1; rewrite lee_fin; lra.
- have h1 : (r - 1)%:E < r%:E by rewrite lte_fin; lra.
  by have := hc _ h1; rewrite leeNy_eq.
- have h1 : (s + 1)%:E < +oo by exact: ltry.
  have := hc _ h1; rewrite lee_fin; lra.
- have h1 : (0 : R)%:E < +oo by exact: ltry.
  by have := hc _ h1; rewrite leeNy_eq.
Qed.

(** Source for [ereal_ge_real_approx]: supporting the dual density
    statement: L <= l whenever every real c > l satisfies L <= c. *)
Lemma ereal_ge_real_approx (l L : \bar R) :
  (forall c : R, l < c%:E -> L <= c%:E) -> L <= l.
Proof.
move=> hc; rewrite -leeN2; apply: ereal_le_real_approx=> c hcl.
have h1 : l < (- c)%:E by rewrite EFinN lteNr.
by rewrite leeNr -EFinN; exact: hc _ h1.
Qed.

(** Source for [limn_einfE]: supporting identification of the lower limit
    with the supremum of the tail infima, Federer 2.3.2. *)
Lemma limn_einfE u : limn_einf u = ereal_sup (range (einfs u)).
Proof. by rewrite limn_einf_lim; apply/cvg_lim=> //; exact: cvg_einfs_sup. Qed.

(** Source for [limn_esupE]: supporting identification of the upper limit
    with the infimum of the tail suprema, Federer 2.3.2. *)
Lemma limn_esupE u : limn_esup u = ereal_inf (range (esups u)).
Proof. by rewrite limn_esup_lim; apply/cvg_lim=> //; exact: cvg_esups_inf. Qed.

(** Source for [limn_einf_gt]: supporting consequence of Federer 2.3.2:
    a number below the lower limit is eventually exceeded. *)
Lemma limn_einf_gt u (c : \bar R) : c < limn_einf u -> \forall n \near \oo, c < u n.
Proof.
rewrite limn_einfE=> /ereal_sup_gt [_ [N _ <-] hcN].
exists N=> // n /= hn.
apply: (lt_le_trans hcN); apply: ereal_inf_lbound; by exists n.
Qed.

(** Source for [limn_esup_lt]: supporting consequence of Federer 2.3.2:
    a number above the upper limit eventually exceeds the sequence. *)
Lemma limn_esup_lt u (c : \bar R) : limn_esup u < c -> \forall n \near \oo, u n < c.
Proof.
rewrite limn_esupE=> /ereal_inf_lt [_ [N _ <-] hcN].
exists N=> // n /= hn.
apply: (le_lt_trans _ hcN); apply: ereal_sup_ubound; by exists n.
Qed.

(** Source for [limn_einf_ge]: supporting criterion of Federer 2.3.2: the
    lower limit is at least l if every real c < l is eventually a lower
    bound. *)
Lemma limn_einf_ge u (l : \bar R) :
  (forall c : R, c%:E < l -> \forall n \near \oo, c%:E <= u n) -> l <= limn_einf u.
Proof.
move=> h; rewrite limn_einfE; apply: ereal_le_real_approx=> c hcl.
have [N _ hN] := h c hcl.
apply: le_ereal_sup_tmp; exists (einfs u N); first by exists N.
apply: le_ereal_inf_tmp=> _ [k hk <-]; exact: hN k hk.
Qed.

(** Source for [limn_esup_le]: supporting criterion of Federer 2.3.2: the
    upper limit is at most l if every real c > l is eventually an upper
    bound. *)
Lemma limn_esup_le u (l : \bar R) :
  (forall c : R, l < c%:E -> \forall n \near \oo, u n <= c%:E) -> limn_esup u <= l.
Proof.
move=> h; rewrite limn_esupE; apply: ereal_ge_real_approx=> c hcl.
have [N _ hN] := h c hcl.
apply: ge_ereal_inf; exists (esups u N); first by exists N.
apply: ge_ereal_sup=> _ [k hk <-]; exact: hN k hk.
Qed.

End ExtendedLimits.

Section RealBounds.
Variable R : realType.
Local Open Scope ring_scope.

(** Source for [real_cvg_eventual_bounds]: supporting convergence of a
    real sequence to a from eventual strict bounds on both sides. *)
Lemma real_cvg_eventual_bounds (v : nat -> R) (a : R) :
  (forall c, c < a -> \forall n \near \oo, c < v n) ->
  (forall c, a < c -> \forall n \near \oo, v n < c) -> v @ \oo --> a.
Proof.
move=> hlo hhi; apply/(@cvgrPdist_lt R R^o)=> e he.
have h1 : a - e < a by lra.
have h2 : a < a + e by lra.
near=> n.
have hl : a - e < v n by near: n; exact: hlo _ h1.
have hh : v n < a + e by near: n; exact: hhi _ h2.
rewrite ltr_norml; apply/andP; split; lra.
Unshelve. all: end_near.
Qed.

(** Source for [real_cvg_eventually_gt]: supporting the eventual lower
    bound of a convergent real sequence by any number below its limit. *)
Lemma real_cvg_eventually_gt (v : nat -> R) (a c : R) :
  v @ \oo --> a -> c < a -> \forall n \near \oo, c < v n.
Proof.
move=> hv hc; have he : 0 < a - c by lra.
move/(@cvgrPdist_lt R R^o): hv=> /(_ _ he); apply: filterS=> n hn.
have := ler_norm (a - v n); lra.
Qed.

(** Source for [real_cvg_eventually_lt]: supporting the eventual upper
    bound of a convergent real sequence by any number above its limit. *)
Lemma real_cvg_eventually_lt (v : nat -> R) (a c : R) :
  v @ \oo --> a -> a < c -> \forall n \near \oo, v n < c.
Proof.
move=> hv hc; have he : 0 < c - a by lra.
move/(@cvgrPdist_lt R R^o): hv=> /(_ _ he); apply: filterS=> n hn.
rewrite distrC in hn; have := ler_norm (v n - a); lra.
Qed.

(** Source for [ereal_cvg_eventual_bounds]: supporting convergence of a
    sequence of extended real numbers to a real number a from eventual
    strict real bounds on both sides. *)
Lemma ereal_cvg_eventual_bounds (u : nat -> \bar R) (a : R) :
  (forall c, c < a -> \forall n \near \oo, (c%:E < u n)%E) ->
  (forall c, a < c -> \forall n \near \oo, (u n < c%:E)%E) -> u @ \oo --> a%:E.
Proof.
move=> hlo hhi.
have h1 : a - 1 < a by lra.
have h2 : a < a + 1 by lra.
have hfin : \forall n \near \oo, u n \is a fin_num.
  apply: filterS (filterI (hlo _ h1) (hhi _ h2))=> n [hl hh].
  rewrite fin_numE; apply/andP; split; apply/eqP=> hn; rewrite hn in hl hh.
  - by rewrite ltNge leNye in hl.
  - by rewrite ltNge leey in hh.
apply/fine_cvgP; split; first exact: hfin.
apply: real_cvg_eventual_bounds=> c hc.
- apply: filterS (filterI hfin (hlo _ hc))=> n [hf hl] /=.
  by rewrite -lte_fin fineK.
- apply: filterS (filterI hfin (hhi _ hc))=> n [hf hh] /=.
  by rewrite -lte_fin fineK.
Qed.

End RealBounds.
