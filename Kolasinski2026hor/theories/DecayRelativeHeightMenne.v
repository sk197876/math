(** Kolasiński, Lemma 9.21. Apply Menne (2012), 5.7(8),
    to the same restricted varifold and the same base fibres as
    in the Lipschitz approximation of 9.10. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanRectangularAdjoint MetricSubsetBackground MeasureUP MeasureBasic MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import ApproximationStatement MultiplePoints MatchingMetric MultilayerStatements.
From Menne2012 Require Import Lemma57Statement Lemma57HeightStatement Lemma57HeightCoverNorm Lemma57Height.
From MK2 Require Import Section8LemmaSetting Section8LipschitzBound DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightMenne.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Variables (M L delta : R).

Theorem mk2_9_21_menne_height_on_approximation_fibres :
  (0 < k)%N -> (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < L -> 0 < delta <= 1 ->
  exists eta8 eta : R, 0 < eta8 /\ 0 < eta /\
    forall (gamma epsilon r : R) (h : \bar R) T (p : Hom (E n) (E k)) (q : Hom (E n) (E l))
      (U : set (X n)) (V : set (Loc U) -> \bar R) (f : X k -> QQ),
    0 < gamma <= eta -> 0 < epsilon <= eta -> mk2_8_2_data Q M delta r h T p q V ->
    let C := menne_cylinder T 0 r h in
    let U0 := mk2_8_2_U0 T r h in
    let V0 := @allard_local_open_restrict R n k U U0 V in
    let mu := local_varifold_weight V in
    let mu0 := local_varifold_weight V0 in
    let variation := @allard_local_total_first_variation R n k U V in
    let variation0 := @allard_local_total_first_variation R n k U0 V0 in
    let A := C `\` menne_3_15_bad_set mu variation (menne_local_tilt T V) C r gamma in
    let H := menne_3_15_H mu0 variation0 (menne_local_tilt T V0) C r epsilon delta in
    mk2_8_2_f_requirement mu p q A f ->
    @menne2012_5_7_8_height_conclusion R k l Q T p q (euclidean_rectangular_adjoint p)
      (mk2_8_2_X mu p A Q) f mu0 H r L h (euclidean_rectangular_adjoint q) eta8
      (@menne2012_5_7_8_height_constant R k).
Proof.
move=> k0 l0 Q0 M1 L0 d_range.
have [eta8 [eta8_0 obtain_eta]] := @menne2012_5_7_8 R k delta delta k0 d_range d_range.
have [eta [eta0 approximate]] := obtain_eta l Q L M delta delta delta l0 Q0 L0 M1 d_range d_range d_range.
exists eta8, eta; split; first exact eta8_0.
split; first exact eta0.
move=> gamma epsilon r h T p q U V f gamma_range epsilon_range data C U0 V0 mu mu0 variation variation0 A H requirement.
have [[_ _ r0 _ _] frame [_ sub_U0 _ integral_V _] _ _] := data.
have is_V := integral_V.1.
have data_M := @mk2_8_2_restricted_hypotheses R k l Q M delta eta gamma r h T p q U V data gamma_range.
have [_ _ _ upper_eq density_eq] := mk2_8_2_restriction_agreement sub_U0 is_V.
have bad_eq := mk2_8_2_restriction_bad_set sub_U0 is_V gamma r0.
have sub_C : C `<=` U0 := @mk2_8_2_cylinder_U0 R k l T r h r0.
have sub_A : A `<=` U0 by move=> z [Cz _]; exact: sub_C.
have [X_eq requirement_eq] := @mk2_8_2_X_congr R k l mu0 mu p q A Q f
  (fun z hz => upper_eq z (sub_A z hz)) (fun z c hz => density_eq z c (sub_A z hz)).
have X1_eq : menne2012_X1 mu0 p A r Q = mk2_8_2_X mu p A Q.
  rewrite -X_eq; apply: esym.
  exact: (@mk2_8_2_X_menne R k l mu0 T p q r h A Q frame (fun z hz => hz.1) Q0).
have requirement0 : menne2012_f_requirement mu0 p q A r f.
  move=> x z hx hz.
  have hx0 : mk2_8_2_X mu0 p A Q x by rewrite X_eq -X1_eq.
  exact: ((proj2 requirement_eq) requirement x z hx0 hz).
have requirement_M :
    menne2012_f_requirement mu0 p q (C `\` menne_3_15_bad_set mu0 variation0 (menne_local_tilt T V0) C r gamma) r f.
  by rewrite bad_eq.
have [j [i [pj [qi [decompose conclusion]]]]] := approximate r h T p q V0 gamma epsilon f epsilon_range data_M requirement_M.
have [_ [_ [_ [canonical [pj0 [qi0 [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have j_eq : j = euclidean_rectangular_adjoint p.
  apply: hom_ext=> x.
  have same := decompose (euclidean_rectangular_adjoint p x).
  by rewrite pj0 qj0 (lin0 (hom_linear i)) addr0 in same.
have i_eq : i = euclidean_rectangular_adjoint q.
  apply: hom_ext=> y.
  have same := decompose (euclidean_rectangular_adjoint q y).
  by rewrite qi0 pi0 (lin0 (hom_linear j)) add0r in same.
by rewrite j_eq i_eq bad_eq -/A X1_eq in conclusion.
Qed.

End DecayRelativeHeightMenne.
