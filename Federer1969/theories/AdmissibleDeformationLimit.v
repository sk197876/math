(** Federer (1969), 4.2.2, p. 397: the limits
    f_{#u}T = lim_{r->0+} f#(T restricted to U_r) and
    H_u(f,g)T = lim_{r->0+} h#([0,1] x (T restricted to U_r)).
    Federer uses the M completeness of the flat chains F_m(R^k).  The
    library proves no general mass completeness; we use instead the
    completeness theorem for normal currents in a fixed compact set,
    applied along a sequence of good radii r_j -> 0+.  This file states
    the limit for an arbitrary family G : R -> C, so that it serves both
    limits of 4.2.2 and the corresponding constructions modulo nu. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces SmoothCompactSet
  CurrentMassSealed CurrentMassBasic CurrentFiniteMassTriangle
  CurrentMassZeroDetection CurrentSliceFlatLength NormalCurrentsUP
  FlatCurrentsUP CompactNormalCurrentMassLimit ArchimedeanReciprocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables k p : nat.
Local Notation Y := (R_n R k).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Variable V : set Y.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Local Notation C := (@current_space R h2 k V hV p).
Local Notation M := (@CurrentMass.value R h2 k p V hV).

(** Source for [admissible_mass_triangle]: M(A + B) <= M(A) + M(B),
    also when a mass is infinite; the mass of Federer 4.1.7, p. 358,
    used for the Cauchy estimates of 4.2.2, p. 397. *)
Lemma admissible_mass_triangle (A B : C) : (M (A + B) <= M A + M B)%E.
Proof.
have hA0 := current_mass_nonnegative A; have hB0 := current_mass_nonnegative B.
case: (ltP (M A) +oo%E)=> hA; last first.
  have -> : M A = +oo%E by apply/eqP; rewrite eq_le leey hA.
  by rewrite addye ?leey // gt_eqF // (lt_le_trans _ hB0) ?ltNye.
case: (ltP (M B) +oo%E)=> hB; last first.
  have -> : M B = +oo%E by apply/eqP; rewrite eq_le leey hB.
  by rewrite addey ?leey // gt_eqF // (lt_le_trans _ hA0) ?ltNye.
exact: current_finite_mass_triangle.
Qed.

(** Source for [admissible_mass_difference_triangle]:
    M(A - B) <= M(A - Z) + M(Z - B), the triangle inequality used in
    Federer 4.2.2, p. 397. *)
Lemma admissible_mass_difference_triangle (A B Z : C) :
  (M (A - B) <= M (A - Z) + M (Z - B))%E.
Proof.
have -> : A - B = (A - Z) + (Z - B) by rewrite addrA subrK.
exact: admissible_mass_triangle.
Qed.

(** Source for [admissible_mass_difference_symmetric]: M(A - B) =
    M(B - A), Federer 4.1.7, p. 358, used in 4.2.2, p. 397. *)
Lemma admissible_mass_difference_symmetric (A B : C) : M (A - B) = M (B - A).
Proof. by rewrite -opprB current_mass_negate. Qed.

(** Source for [is_admissible_limit]: S = lim_{r->0+} G(r) in mass,
    the sense of the limits defining f_{#u}T and H_u(f,g)T in
    Federer 4.2.2, p. 397. *)
Definition is_admissible_limit (G : R -> C) (S : C) : Prop :=
  forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall r : R, 0 < r -> r < d -> (M (S - G r) <= e%:E)%E.

(** Source for [admissible_limit]: the value lim_{r->0+} G(r) of
    Federer 4.2.2, p. 397; it is zero when no limit exists, a case
    never used. *)
Definition admissible_limit (G : R -> C) : C :=
  match pselect (exists S, is_admissible_limit G S) with
  | left h => projT1 (cid h)
  | right _ => 0
  end.

(** Source for [admissible_limit_unique]: a mass limit is unique, since
    M(T) = 0 implies T = 0, Federer 4.1.7, p. 358, supporting the
    definitions of Federer 4.2.2, p. 397. *)
Lemma admissible_limit_unique (G : R -> C) (S S' : C) :
  is_admissible_limit G S -> is_admissible_limit G S' -> S = S'.
Proof.
move=> hS hS'; apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: current_mass_zero_implies_zero.
apply/eqP; rewrite eq_le current_mass_nonnegative andbT.
apply/lee_addgt0Pr=> e he; rewrite add0e.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d [hd hSd]] := hS _ he2; have [d' [hd' hSd']] := hS' _ he2.
pose r := Num.min d d' / 2.
have hm : 0 < Num.min d d' by rewrite lt_min hd hd'.
have hr : 0 < r by rewrite divr_gt0 ?ltr0n.
have hrm : r < Num.min d d' by rewrite /r ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
have hrd : r < d by apply: lt_le_trans hrm _; rewrite ge_min lexx.
have hrd' : r < d' by apply: lt_le_trans hrm _; rewrite ge_min lexx orbT.
apply: le_trans (admissible_mass_difference_triangle S S' (G r)) _.
rewrite (admissible_mass_difference_symmetric (G r)).
apply: le_trans (leeD (hSd r hr hrd) (hSd' r hr hrd')) _.
by rewrite -EFinD lee_fin -splitr.
Qed.

(** Source for [admissible_limit_spec]: the chosen value is a limit
    whenever a limit exists, Federer 4.2.2, p. 397. *)
Lemma admissible_limit_spec (G : R -> C) :
  (exists S, is_admissible_limit G S) ->
  is_admissible_limit G (admissible_limit G).
Proof.
move=> h; rewrite /admissible_limit; case: pselect=> [h'|//].
exact: projT2 (cid h').
Qed.

(** Source for [admissible_limit_eq]: the chosen value equals every mass
    limit, Federer 4.2.2, p. 397. *)
Lemma admissible_limit_eq (G : R -> C) (S : C) :
  is_admissible_limit G S -> admissible_limit G = S.
Proof.
move=> hS; have hE : exists S', is_admissible_limit G S' by exists S.
exact: admissible_limit_unique (admissible_limit_spec hE) hS.
Qed.

(** Source for [admissible_limit_mass_bound]: a mass limit inherits a
    uniform mass bound, M(lim G) <= c whenever M(G(r)) <= c for small
    r > 0; supporting the mass bounds in Federer 4.2.2, p. 397. *)
Lemma admissible_limit_mass_bound (G : R -> C) (S : C) (c : \bar R) (d0 : R) :
  is_admissible_limit G S -> 0 < d0 ->
  (forall r, 0 < r -> r < d0 -> (M (G r) <= c)%E) -> (M S <= c)%E.
Proof.
move=> hS hd0 hc; apply/lee_addgt0Pr=> e he.
have [d [hd hSd]] := hS _ he.
pose r := Num.min d d0 / 2.
have hm : 0 < Num.min d d0 by rewrite lt_min hd hd0.
have hr : 0 < r by rewrite divr_gt0 ?ltr0n.
have hrm : r < Num.min d d0 by rewrite /r ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
have hrd : r < d by apply: lt_le_trans hrm _; rewrite ge_min lexx.
have hrd0 : r < d0 by apply: lt_le_trans hrm _; rewrite ge_min lexx orbT.
have -> : S = (S - G r) + G r by rewrite subrK.
apply: le_trans (admissible_mass_triangle _ _) _.
by rewrite addeC; apply: leeD; [exact: hc|exact: hSd].
Qed.

Variable K : smooth_compact_set hNY V.

(** Source for [admissible_limit_exists]: existence of
    lim_{r->0+} G(r) in Federer 4.2.2, p. 397.  The hypotheses are the
    Cauchy estimate of p. 397 and normal values G(r), supported in a
    fixed compact set K, for arbitrarily small r > 0.  The limit is a
    flat chain supported in K.  This replaces Federer's appeal to the M
    completeness of F_m(R^k). *)
Theorem admissible_limit_exists (G : R -> C) :
  (forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall s r : R, 0 < s -> s < d -> 0 < r -> r < d ->
      (M (G s - G r) <= e%:E)%E) ->
  (forall d : R, 0 < d -> exists r : R,
    [/\ 0 < r, r < d & @normal_currents_supported_in R h2 k V hV p K (G r)]) ->
  exists S : C, @is_flat_current_supported_in R h2 k p V hV K S /\
    is_admissible_limit G S.
Proof.
move=> hCauchy hGood.
pose t (j : nat) : R := j.+1%:R^-1.
have ht0 j : 0 <= t j by rewrite /t invr_ge0 ler0n.
have htDec j : 0 < t j - t j.+1.
  by rewrite subr_gt0 /t ltf_pV2 ?posrE ?ltr0n ?ltr_nat.
have /choice [d hd] : forall j : nat, exists d : R, 0 < d /\
    forall s r : R, 0 < s -> s < d -> 0 < r -> r < d ->
      (M (G s - G r) <= (t j - t j.+1)%:E)%E.
  by move=> j; exact: hCauchy.
have /choice [pick hpick] : forall d : R, exists r : R, 0 < d ->
    [/\ 0 < r, r < d & @normal_currents_supported_in R h2 k V hV p K (G r)].
  move=> d'; case: (pselect (0 < d'))=> hd'.
    by have [r hr] := hGood d' hd'; exists r.
  by exists 0.
have htMono i j : (i <= j)%N -> t j <= t i.
  by move=> hij; rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
pose rs := fix rs (j : nat) : R :=
  if j is j'.+1 then pick (Num.min (Num.min (d j) (rs j')) (t j))
  else pick (Num.min (d 0%N) (t 0%N)).
have hrs j : [/\ 0 < rs j, rs j < d j, rs j < t j &
    @normal_currents_supported_in R h2 k V hV p K (G (rs j))].
  elim: j=> [|j [hj0 hjd hjt hjN]].
    have hm : 0 < Num.min (d 0%N) (t 0%N).
      by rewrite lt_min (hd 0%N).1 /t invr_gt0 ltr0n.
    have [h0 hlt hN] := hpick _ hm.
    by move: hlt; rewrite lt_min=> /andP [hl1 hl2].
  have hm : 0 < Num.min (Num.min (d j.+1) (rs j)) (t j.+1).
    by rewrite !lt_min (hd j.+1).1 hj0 /t invr_gt0 ltr0n.
  have [h0 hlt hN] := hpick _ hm.
  by move: hlt; rewrite !lt_min=> /andP [/andP [hl1 hl2] hl3].
have hrsDec j : rs j.+1 < rs j.
  have [hj0 _ _ _] := hrs j.
  have hm : 0 < Num.min (Num.min (d j.+1) (rs j)) (t j.+1).
    by rewrite !lt_min (hd j.+1).1 hj0 /t invr_gt0 ltr0n.
  have [_ hlt _] := hpick _ hm.
  by move: hlt; rewrite !lt_min=> /andP [/andP [hl1 hl2] hl3].
have hrsN j : @normal_currents_supported_in R h2 k V hV p K (G (rs j)).
  by case: (hrs j).
have hrsStep j : (M (G (rs j.+1) - G (rs j)) <= (t j - t j.+1)%:E)%E.
  have [hj0 hjd _ _] := hrs j; have [hj10 _ _ _] := hrs j.+1.
  exact: (hd j).2 _ _ hj10 (lt_trans (hrsDec j) hjd) hj0 hjd.
have [S [hSflat [hSmass _]]] := @compact_normal_current_mass_limit R h2 k p V
  hV K (fun j => G (rs j)) t hrsN ht0 hrsStep
  (fun e he => real_reciprocal_below he).
exists S; split=> // e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [j1 hj1] := real_reciprocal_below he2.
have [d' [hd' hCd']] := hCauchy _ he2.
have [j2 hj2] := real_reciprocal_below hd'.
pose J := (j1 + j2)%N.
have [hJ0 _ hJt _] := hrs J.
have hJd' : rs J < d'.
  apply: lt_trans hJt _.
  by apply: le_lt_trans (htMono _ _ (leq_addl j1 j2)) hj2.
have hJe : t J < e / 2.
  by apply: le_lt_trans (htMono _ _ (leq_addr j2 j1)) hj1.
exists (Num.min d' (rs J)); split; first by rewrite lt_min hd' hJ0.
move=> r hr hrd.
have hrd' : r < d' by apply: lt_le_trans hrd _; rewrite ge_min lexx.
apply: le_trans (admissible_mass_difference_triangle S (G r) (G (rs J))) _.
apply: le_trans (leeD (hSmass J) (hCd' _ _ hJ0 hJd' hr hrd')) _.
by rewrite -EFinD lee_fin [X in _ <= X](splitr e) lerD2r ltW.
Qed.
End AdmissibleDeformationLimit.
