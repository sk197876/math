(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.7 (thm:bounded), lines 1120–1135 of the manuscript: the
    packing argument showing that spt μ_ρ' is bounded. If W is bounded,
    c_0 > 0, and μ_ρ' U(a, 1) >= c_0 for a ∈ spt μ_ρ' \ W, then for points
    a_1, ..., a_N ∈ spt μ_ρ' \ W with |a_i - a_j| >= 2 for i ≠ j the balls
    U(a_i, 1) are disjoint and N c_0 <= μ_ρ'(R^{n+1}) < ∞; choosing such
    points with N maximal, spt μ_ρ' \ W ⊆ U(a_1, 2) ∪ ... ∪ U(a_N, 2),
    hence spt μ_ρ' ⊆ B(0, R_1) for some 0 < R_1 < ∞.

    The argument is stated for any measure μ over R^d for which the open
    balls of radius 1 are μ measurable and μ(R^d) < ∞; the finite families
    are sequences. Measures and supports are those of Federer 2.1.2, p. 54,
    and 2.2.1, p. 60 ([measure_support]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerNormInequalities
  HilbertFormCompactness MeasureUP MeasureBasic MeasureFiniteAdditivity
  MeasureSupport NormClassOneUP NormCompactFunctionBound NormOpenDomainLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory Num.Def.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SupportPacking.
Variables (R : realType) (d : nat).
Local Notation Y := (R_n R d).
Local Notation hY := (@euclidean_inner_productP R d).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation NTY := (real_norm_metric_space hNY).
Local Notation B a := [set y : NTY | NY (y - a) < 1].

(** Source for [hsys_compact_norm_bounded]: a compact subset K of R^d is
    bounded (Federer 2.1.11 and 3.1.13, p. 224,
    [norm_class_zero_compact_bounded], for the identity map). Used for
    "Since K_ρ' is compact, W is bounded" in the proof of 4.7. *)
Lemma hsys_compact_norm_bounded (K : set NTY) :
  compact K -> exists M : R, 0 < M /\ forall k, K k -> NY k <= M.
Proof.
move=> hK.
have hid : norm_class_zero NY NY setT (fun y : Y => y).
  move=> a _; split; first exact: norm_full_domain_interior.
  move=> e he; exists e; split=> // h _ hh.
  by rewrite addrC addKr.
have hK' : compact [set x : NTY | K x] by [].
have := @norm_class_zero_compact_bounded R Y Y NY NY hNY hNY setT K
  (fun y => y) hK' (fun y _ => Logic.I) hid.
by [].
Qed.

Variable mu : set NTY -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hball : forall a : Y, measure_measurable mu (B a).
Hypothesis hfin : (mu setT < +oo)%E.

(** Source for [hsys_separated]: a finite family a_1, ..., a_N with
    |a_i - a_j| >= 2 for i ≠ j, as in the proof of 4.7. *)
Definition hsys_separated (s : seq Y) : bool :=
  pairwise (fun x y : Y => `[< 2 <= NY (x - y) >]) s.

(** Source for [hsys_ball_union]: the union U(a_1, 1) ∪ ... ∪ U(a_N, 1)
    of the proof of 4.7. *)
Definition hsys_ball_union (s : seq Y) : set NTY :=
  [set y | has (fun a => `[< NY (y - a) < 1 >]) s].

(** Source for [hsys_separated_mass]: Kolasiński (2026), proof of 4.7: if
    a_1, ..., a_N satisfy μ U(a_i, 1) >= c_0 and |a_i - a_j| >= 2 for
    i ≠ j, then the balls U(a_i, 1) are disjoint and
    N c_0 <= μ(U(a_1, 1) ∪ ... ∪ U(a_N, 1)) (Federer 2.1.2, p. 54,
    [measure_disjoint_union]). *)
Lemma hsys_separated_mass (S : set Y) (c0 : R) (s : seq Y) :
  (forall a, S a -> (c0%:E <= mu (B a))%E) ->
  all (fun a => `[< S a >]) s -> hsys_separated s ->
  (((size s)%:R * c0)%:E <= mu (hsys_ball_union s))%E.
Proof.
move=> hS; elim: s => [|a s IH] /=.
  by rewrite mul0r; move=> _ _; exact: measure_nonnegative.
move=> /andP[/asboolP ha hs] /andP[has hsep].
have hd : forall y, B a y -> hsys_ball_union s y -> False.
  move=> y hya /hasP[b hb /asboolP hyb].
  have /asboolP h2 := allP has b hb.
  have e : a - b = (a - y) + (y - b) by rewrite addrA subrK.
  have hay : NY (a - y) < 1 by rewrite -opprB inner_normN.
  have := inner_norm_triangle hY (a - y) (y - b).
  by rewrite -e; lra.
have hsub : B a `|` hsys_ball_union s `<=` hsys_ball_union (a :: s).
  move=> y [hy|hy]; rewrite /hsys_ball_union /=; apply/orP.
    by left; apply/asboolP.
  by right.
apply: le_trans (measure_mono hm hsub).
rewrite (measure_disjoint_union (hball a) hd).
rewrite -addn1 natrD mulrDl mul1r EFinD addeC.
exact: leeD (hS a ha) (IH hs hsep).
Qed.

(** Source for [hsys_support_packing]: Kolasiński (2026), proof of 4.7,
    lines 1124–1135: if W ⊆ B(0, R_2), c_0 > 0, and μ U(a, 1) >= c_0 for
    a ∈ spt μ \ W, then there is 0 < R_1 < ∞ with spt μ ⊆ B(0, R_1). The
    points a_1, ..., a_N ∈ spt μ \ W with |a_i - a_j| >= 2 for i ≠ j are
    chosen with N maximal ([ex_maxnP]), N being bounded by
    μ(R^d) / c_0 ([hsys_separated_mass]); then
    spt μ \ W ⊆ U(a_1, 2) ∪ ... ∪ U(a_N, 2). *)
Theorem hsys_support_packing (W : set Y) (R2 c0 : R) :
  0 < c0 -> (forall y, W y -> NY y <= R2) ->
  (forall a, measure_support mu a -> ~ W a -> (c0%:E <= mu (B a))%E) ->
  exists R1 : R, 0 < R1 /\ forall a, measure_support mu a -> NY a <= R1.
Proof.
move=> hc0 hW hlow.
pose S := fun a => measure_support mu a /\ ~ W a.
have hS a : S a -> (c0%:E <= mu (B a))%E by move=> [h1 h2]; exact: hlow.
pose m := fine (mu setT).
have hmf : mu setT \is a fin_num.
  by rewrite ge0_fin_numE //; exact: measure_nonnegative.
have hmE : mu setT = m%:E by rewrite /m fineK.
have hm0 : 0 <= m by rewrite -lee_fin -hmE; exact: measure_nonnegative.
pose good := fun s : seq Y => all (fun a => `[< S a >]) s && hsys_separated s.
have hgood s : good s -> (size s <= truncn (m / c0))%N.
  move=> /andP[hs hsep].
  rewrite truncn_ge_nat; last by rewrite divr_ge0 // ltW.
  rewrite ler_pdivlMr // -lee_fin -hmE.
  apply: le_trans (hsys_separated_mass hS hs hsep) _.
  exact: (measure_mono hm (@subsetT _ (hsys_ball_union s))).
pose P := fun N : nat => `[< exists s, good s /\ size s = N >].
have exP : exists N, P N by exists 0%N; apply/asboolP; exists [::].
have ubP N : P N -> (N <= truncn (m / c0))%N.
  by move=> /asboolP[s [hs <-]]; exact: hgood.
case: (ex_maxnP exP ubP) => N /asboolP[s [hs hN]] hmax.
have hnear a : S a -> exists2 b, b \in s & NY (a - b) < 2.
  move=> ha; apply: contrapT => hno.
  have hfar : all (fun b => `[< 2 <= NY (a - b) >]) s.
    apply/allP => b hb; apply/asboolP; rewrite leNgt; apply/negP => hlt.
    by apply: hno; exists b.
  have hgood' : good (a :: s).
    case/andP: hs => hs1 hs2; rewrite /good /= hs1 andbT.
    apply/andP; split; first exact/asboolP.
    by rewrite /hsys_separated /= hfar.
  have hP' : P (size (a :: s)).
    by apply/asboolP; exists (a :: s).
  by have := hmax _ hP'; rewrite /= hN ltnn.
pose Mx := foldr (fun b x => Num.max (NY b) x) 0 s.
have hMx b : b \in s -> NY b <= Mx.
  rewrite /Mx; elim: (s) => [|c t IH] //=; rewrite inE => /orP[/eqP->|hb].
    by rewrite le_max lexx.
  by rewrite le_max (IH hb) orbT.
exists (Num.max (Num.max R2 (Mx + 2)) 1); split.
  by apply: lt_le_trans ltr01 _; rewrite le_max lexx orbT.
move=> a ha; have [hWa|hWa] := pselect (W a).
  apply: le_trans (hW a hWa) _.
  by rewrite le_max le_max lexx.
have [b hb hab] := hnear a (conj ha hWa).
have e : a = (a - b) + b by rewrite subrK.
rewrite e; apply: le_trans (inner_norm_triangle hY _ _) _.
rewrite le_max; apply/orP; left; rewrite le_max; apply/orP; right.
by have := hMx b hb; lra.
Qed.

End SupportPacking.
