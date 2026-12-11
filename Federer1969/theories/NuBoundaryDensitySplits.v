(** Federer (1969), 4.2.15, p. 412, modulo nu on pp. 428--429:
    a finite disjoint family of splitting parts can be removed
    and replaced, using the original modular variation. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  SmoothCompactSet IntegralCurrentClassesUP IntegralCurrentAlgebra
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuSplit FlatChainsModNuSplitAlgebra FlatChainsModNuSliceLimit
  FlatChainsModNuVariationNegate NuDeformationMassZero
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensitySplits.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation gif := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation VV := (@nu_variation R h2 n Full hFull nu m).
Local Notation splitW := (@nu_split_witness R h2 n Full hFull nu m).

(** Source for [nu_boundary_density_split_from_carriers]: the support
    conditions of Federer 4.2.26, p. 428, imply modular splitting when
    a measurable set carries one piece and its complement the other. *)
Local Lemma nu_boundary_density_split_from_carriers (T Q : C) (A : set UT) :
  gif T -> gif Q -> (Mnu T < +oo)%E -> (Mnu Q < +oo)%E ->
  (forall P : C, gif P -> (Mnu P < +oo)%E -> measure_measurable (VV P) A) ->
  VV Q (~` A) = 0%E -> VV (T - Q) A = 0%E -> splitW A T Q.
Proof.
move=> hT hQ hMT hMQ hMeas hOut hIn.
pose Z := T - Q.
have hZ := nu_gif_sub hT hQ.
have hMZ := nu_mass_sub_finite hT hQ hMT hMQ.
have hmQ := (nu_variation_total hQ hMQ).1.
have hmZ := (nu_variation_total hZ hMZ).1.
have eT : Q + Z = T by rewrite /Z addrC subrK.
have hbT B := nu_variation_subadditive hQ hZ hMQ hMZ B.
have eQ : Q = T - Z by rewrite /Z opprB addrC subrK.
have hbQ B : (VV Q B <= VV T B + VV Z B)%E.
  rewrite {1}eQ; apply: le_trans (nu_variation_subadditive
    hT (nu_gif_neg hZ) hMT _ B) _.
    by rewrite nu_mass_negate.
  by rewrite (nu_variation_negate hZ hMZ).
have hbZ B : (VV Z B <= VV T B + VV Q B)%E.
  rewrite /Z; apply: le_trans (nu_variation_subadditive
    hT (nu_gif_neg hQ) hMT _ B) _.
    by rewrite nu_mass_negate.
  by rewrite (nu_variation_negate hQ hMQ).
split=> //; split=> //; split; last by split.
move=> B; apply/eqP; rewrite eq_le -{1}eT hbT /=.
have hZ0 : VV Z (B `&` A) = 0%E :=
  @measure_null_subset R UT (VV Z) hmZ (B `&` A) A (fun x hx => hx.2) hIn.
have hQ0 : VV Q (B `\` A) = 0%E :=
  @measure_null_subset R UT (VV Q) hmQ (B `\` A) (~` A) (fun x hx => hx.2) hOut.
have hQ1 := hbQ (B `&` A); rewrite hZ0 adde0 in hQ1.
have hZ1 := hbZ (B `\` A); rewrite hQ0 adde0 in hZ1.
rewrite (hMeas Q hQ hMQ B) (hMeas Z hZ hMZ B) hZ0 hQ0 adde0 add0e.
rewrite (hMeas T hT hMT B).
exact: leeD hQ1 hZ1.
Qed.

(** Source for [nu_boundary_density_disjoint_split_union]: use the
    disjoint ball replacement of Federer 4.2.15, p. 412, with the
    splitting union law of 4.2.26, p. 429. *)
Lemma nu_boundary_density_disjoint_split_union (T P Q : C) (A B : set UT) :
  gif T -> (Mnu T < +oo)%E -> A `&` B = set0 ->
  (forall Y : C, gif Y -> (Mnu Y < +oo)%E -> measure_measurable (VV Y) B) ->
  splitW A T P -> splitW B T Q -> splitW (A `|` B) T (P + Q).
Proof.
move=> hT hMT hDisj hM hA hB.
have [hP [hMP [_ [hPO _]]]] := hA.
have [hQ [hMQ [_ [hQO hQI]]]] := hB.
have hTP := nu_gif_sub hT hP.
have hMTP := nu_mass_sub_finite hT hP hMT hMP.
apply: (@federer_4_2_26_split_union R h2 n Full hFull nu m A B T P Q
  hT hMT hA).
apply: (nu_boundary_density_split_from_carriers hTP hQ hMTP hMQ hM hQO).
have hP0 : VV P B = 0%E.
  apply: (measure_null_subset (nu_variation_total hP hMP).1 _ hPO).
  move=> x hx ha; have : (A `&` B) x by split.
  by rewrite hDisj.
have hTQ := nu_gif_sub hT hQ.
have hMTQ := nu_mass_sub_finite hT hQ hMT hMQ.
have hD := nu_gif_sub hTP hQ.
have hMD := nu_mass_sub_finite hTP hQ hMTP hMQ.
apply/eqP; rewrite eq_le
  (measure_nonnegative (nu_variation_total hD hMD).1) andbT.
have e : T - P - Q = T - Q + - P by rewrite addrAC.
rewrite e.
have hMP' : (Mnu (- P) < +oo)%E by rewrite nu_mass_negate.
apply: le_trans (nu_variation_subadditive hTQ (nu_gif_neg hP) hMTQ hMP' B) _.
by rewrite (nu_variation_negate hP hMP) hP0 hQI adde0.
Qed.

(** Source for [nu_boundary_density_split_complement_mass]: the
    unchanged part of a modular current after replacement has the
    original mass of the complement, Federer 4.2.15, p. 412. *)
Lemma nu_boundary_density_split_complement_mass (T P : C) (A : set UT) :
  gif T -> (Mnu T < +oo)%E -> splitW A T P ->
  (forall Y : C, gif Y -> (Mnu Y < +oo)%E -> measure_measurable (VV Y) A) ->
  Mnu (T - P) = VV T (~` A).
Proof.
move=> hT hMT [hP [hMP [eT [hPO hTI]]]] hMeas.
have hTP := nu_gif_sub hT hP.
have hMTP := nu_mass_sub_finite hT hP hMT hMP.
rewrite -(nu_variation_total hTP hMTP).2.2 (hMeas _ hTP hMTP setT).
by rewrite setTI setTD hTI add0e eT hPO add0e.
Qed.
(** Source for [nu_boundary_density_split_piece_mass]: the
    removed ball part has precisely its variation mass, by the
    splitting identities on p. 428 in Federer 4.2.26. *)
Lemma nu_boundary_density_split_piece_mass (T P : C) (A : set UT) :
  splitW A T P -> measure_measurable (VV P) A -> Mnu P = VV T A.
Proof.
move=> [hP [hMP [eT [hPO hTI]]]] hA.
rewrite -(nu_variation_total hP hMP).2.2 (hA setT) setTI setTD hPO adde0.
by rewrite eT hTI adde0.
Qed.

(** Source for [nu_boundary_density_split_witness_transport]: a
    splitting depends only on the witness class, Federer 4.2.26,
    p. 428. Its representative can therefore be localized. *)
Lemma nu_boundary_density_split_witness_transport (T P Q : C) (A : set UT) :
  gif T -> (Mnu T < +oo)%E -> gif Q -> splitW A T P ->
  @nu_congruent R h2 n Full hFull nu m P Q -> splitW A T Q.
Proof.
move=> hT hMT hQ [hP [hMP [eT [hPO hTI]]]] hPQ.
have hTP := nu_gif_sub hT hP.
have hTQ := nu_gif_sub hT hQ.
have hMTP := nu_mass_sub_finite hT hP hMT hMP.
have hMQ : (Mnu Q < +oo)%E by rewrite -(federer_4_2_26_mass_congruence hPQ).
have ePQ := nu_variation_congruence hP hQ hMP hPQ.
have eD := nu_variation_congruence hTP hTQ hMTP
  (nu_congruent_sub (@nu_deformation_congruent_refl R h2 n Full hFull nu m T)
    hPQ).
split=> //; split=> //; split; last by rewrite -ePQ -eD.
by move=> B; rewrite eT ePQ eD.
Qed.
End NuBoundaryDensitySplits.
