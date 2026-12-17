(** Federer (1969), 4.3.13, p. 452: the transition of two
    oriented charts has the product of their orientation signs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormDifferentialLocal
  NormDifferentialDirectional NormDifferentialChain NormDifferentialEnlarge NormOpenDomainLaws
  NormBoundedLinearTopology NormClassOneUP NormOpenPreimage InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates EuclideanLinearMaps
  TensorUP ExteriorGrading FiniteExteriorPowers ExteriorMaps ExteriorMapScaling ExteriorMapNormContinuity ExteriorDeterminant
  ExteriorCovectorInner ExteriorNorm InnerUnitNormalization
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  CurrentCoefficientNorms SliceManifoldCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldChartTransition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables D n : nat.
Local Notation X := (R_n R D).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R D)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullY := (fun _ : Y => True).
Local Notation FullX := (fun _ : X => True).
Local Notation A c := (slice_manifold_chart_neighbourhood c).
Local Notation V c := (slice_manifold_chart_parameter c).
Local Notation phi c := (slice_manifold_chart_forward c).
Local Notation chi c := (slice_manifold_chart_backward c).
Local Notation Dchi c := (slice_manifold_chart_differential c).
Local Notation s c := (slice_manifold_chart_sign c).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable P : BT -> real_norm_metric_space (@current_vector_mass_real_norm R h2 D n).
Local Notation chart := (@slice_manifold_chart R h2 D n B P).

(** Source for [slice_manifold_chart_backward_cancel]: the inverse
    relation in the coordinate system of Federer 3.1.19(4), p. 231,
    on the compactly shrunk chart used in 4.3.13, p. 452. *)
Lemma slice_manifold_chart_backward_cancel (c : chart) x :
  (B `&` A c) x -> chi c (phi c x) = x.
Proof.
move=> hx; have [y hy <-] : (chi c @` V c) x by rewrite (slice_manifold_chart_backward_image c).
by rewrite (slice_manifold_chart_cancel c hy).
Qed.
Arguments slice_manifold_chart_backward_cancel c {x} _.

Variables c1 c2 : chart.
Local Notation O := ([set y | V c1 y /\ A c2 (chi c1 y)]).
Local Notation g := (fun y => phi c2 (chi c1 y)).
Local Notation inv := (fun y => phi c1 (chi c2 y)).

(** Source for [slice_manifold_chart_transition_cancel]: the inverse
    coordinate composition on the overlap of the charts in Federer
    4.3.13, p. 452. *)
Lemma slice_manifold_chart_transition_cancel y : O y -> inv (g y) = y.
Proof.
move=> [hy h2y].
have hImage : (chi c1 @` V c1) (chi c1 y) by exists y.
rewrite (slice_manifold_chart_backward_image c1) in hImage.
by rewrite (slice_manifold_chart_backward_cancel c2 (conj hImage.1 h2y)) (slice_manifold_chart_cancel c1 hy).
Qed.

(** Source for [slice_manifold_chart_transition_differential]: the
    positive chart criterion in Federer 4.3.13, p. 452. Apply the
    chain rule 3.1.1(2), p. 210, then the top exterior maps of 1.3.4,
    pp. 15–16, and 1.7.6, p. 33. Normalising the resulting words uses
    the orientation convention of 3.2.25, p. 261. *)
Theorem slice_manifold_chart_transition_differential :
  exists Dg : Y -> Hom Y Y, forall y, O y ->
    has_norm_differential NY NY FullY g y (Dg y) /\
    Num.sg (@euclidean_det R n (hom_as_linear (Dg y))) = s c1 * s c2.
Proof.
have [Dphi hDphi] := slice_manifold_chart_forward_class c2.
pose Dg y := hom_comp (Dphi (chi c1 y)) (Dchi c1 y).
have hO : @open YT O := @norm_class_zero_open_preimage R Y X NY NX hNY hNX
  (V c1) (A c2) (chi c1) (norm_class_one_zero (slice_manifold_chart_backward_field c1))
  (@slice_manifold_chart_neighbourhood_open R h2 D n B P c2).
have hAgree u : O u -> chi c2 (g u) = chi c1 u.
  move=> [hu hTu].
  have hImage : (chi c1 @` V c1) (chi c1 u) by exists u.
  rewrite (slice_manifold_chart_backward_image c1) in hImage.
  exact: (slice_manifold_chart_backward_cancel c2 (conj hImage.1 hTu)).
exists Dg=> y [hy hTy].
have hInterior : norm_domain_interior NY O y.
  apply: (@norm_domain_interior_neighbourhood R Y NY hNY O y).2.
  exact: (open_nbhs_nbhs (conj hO (conj hy hTy))).
have hD1 := @norm_class_one_differential R Y X NY NX (V c1) (chi c1) (Dchi c1)
  (slice_manifold_chart_backward_field c1) y hy.
have hPhiD := @norm_class_one_differential R X Y NX NY (A c2) (phi c2) Dphi
  hDphi (chi c1 y) hTy.
have hG := @norm_differential_chain R Y X Y NY NX NY hNY hNX hNY
  (V c1) (A c2) (chi c1) (phi c2) y _ _ hD1 hPhiD.
split; first exact: (@norm_differential_enlarge R Y Y NY NY O FullY _ y (Dg y)
  (fun _ _ => Logic.I) hG).
have hy2 : V c2 (g y) := slice_manifold_chart_forward_range c2 hTy.
have hD2 := @norm_class_one_differential R Y X NY NX (V c2) (chi c2) (Dchi c2)
  (slice_manifold_chart_backward_field c2) (g y) hy2.
have hComposite := @norm_differential_chain R Y Y X NY NY NX hNY hNY hNX
  O (V c2) g (chi c2) y _ _ hG hD2.
have hCompositeO := @norm_differential_restrict R Y X NY NX _ O _ y _
  (fun u hu => conj hu (slice_manifold_chart_forward_range c2 hu.2)) hInterior hComposite.
have hD1O := @norm_differential_restrict R Y X NY NX (V c1) O (chi c1) y _
  (fun u hu => hu.1) hInterior hD1.
have hChain : hom_comp (Dchi c2 (g y)) (Dg y) = Dchi c1 y :=
  norm_differential_unique hNY hNX
    (@norm_differential_domain_agreement R Y X NY NX hNY O _ (chi c1) y _ hAgree hCompositeO) hD1O.
pose d := @euclidean_det R n (hom_as_linear (Dg y)).
pose v := euclidean_differential_top_word (Dchi c2 (g y)).
pose top := e_lambda (@coordinate_basis R n) (ord_tuple n).
have hTop : exterior_power_map (hom_as_linear (Dg y)) n top = d *: top.
  exact: (@detE R (euclidean_two_nonzero R) n Y (@coordinate_basis R n)
    (@coordinate_basisP R n) (hom_as_linear (Dg y)) top).
have hWord : euclidean_differential_top_word (Dchi c1 y) = d *: v.
  rewrite -hChain /v /euclidean_differential_top_word.
  have hL := @exterior_power_map_e_lambda R Y X [the choiceType of 'I_n]
    (hom_as_linear (hom_comp (Dchi c2 (g y)) (Dg y))) n (@coordinate_basis R n) (ord_tuple n).
  have hR := @exterior_power_map_e_lambda R Y X [the choiceType of 'I_n]
    (hom_as_linear (Dchi c2 (g y))) n (@coordinate_basis R n) (ord_tuple n).
  rewrite -hL -hR -/top.
  have hEq : exterior_power_map (hom_as_linear (hom_comp (Dchi c2 (g y)) (Dg y))) n top =
      exterior_power_map (linear_comp (hom_as_linear (Dchi c2 (g y))) (hom_as_linear (Dg y))) n top.
    by apply: exterior_power_map_ext=> x.
  by rewrite hEq -exterior_power_map_composition hTop linearZ.
have hRatio : `|d|^-1 * d = Num.sg d.
  case: (ltgtP d 0)=> [hNegative|hPositive|hZero].
  - have hNZ : d != 0 by apply/eqP=> he; by rewrite he ltxx in hNegative.
    by rewrite (ltr0_norm hNegative) (ltr0_sg hNegative) invrN mulNr mulVf.
  - have hNZ : d != 0 := lt0r_neq0 hPositive.
    by rewrite (gtr0_norm hPositive) (gtr0_sg hPositive) mulVf.
  - by rewrite hZero normr0 invr0 mulr0 sgr0.
pose o2 := euclidean_differential_orientation (Dchi c2 (g y)).
have hOri : euclidean_differential_orientation (Dchi c1 y) = Num.sg d *: o2.
  by rewrite /o2 /euclidean_differential_orientation hWord -/v /inner_unit_normalization
    inner_normZ invfM !scalerA mulrAC hRatio mulrC.
have hImage : (chi c1 @` V c1) (chi c1 y) by exists y.
rewrite (slice_manifold_chart_backward_image c1) in hImage.
pose b : BT := exist _ (chi c1 y) (mem_set hImage.1).
have hP1 := slice_manifold_chart_orientation c1 hy b (erefl _).
have hP2 := slice_manifold_chart_orientation c2 hy2 b (esym (hAgree y (conj hy hTy))).
have hScaled : (s c1 * Num.sg d) *: o2 = s c2 *: o2 by rewrite -scalerA -hOri -hP1 hP2.
have hInjective := slice_manifold_chart_differential_injective c2 hy2.
have [_ hUnit] := euclidean_differential_orientation_unit_simple hInjective.
have hNZ : o2 != 0.
  apply/eqP=> hz.
  change (@exterior_norm R (euclidean_two_nonzero R) X (@euclidean_inner_product R D)
    (@euclidean_inner_productP R D) n o2 = 1) in hUnit.
  by move/eqP: hUnit; rewrite hz exterior_norm_zero eq_sym oner_eq0.
have hZero : (s c1 * Num.sg d - s c2) *: o2 = 0 by rewrite scalerBl hScaled subrr.
have hScalar : s c1 * Num.sg d = s c2.
  apply/eqP; rewrite -subr_eq0.
  by move/eqP: hZero; rewrite scaler_eq0 (negbTE hNZ) orbF.
have hs1 : s c1 * s c1 = 1.
  by case: (slice_manifold_chart_sign_unit c1)=> ->; rewrite ?mul1r // mulN1r opprK.
by rewrite -hScalar mulrA hs1 mul1r.
Qed.
End SliceManifoldChartTransition.

Arguments slice_manifold_chart_backward_cancel {R h2 D n B P} c {x} _.
Arguments slice_manifold_chart_transition_cancel {R h2 D n B P} c1 c2 {y} _.
