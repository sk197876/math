(** Federer (1969), 4.3.17(1), pp. 457–458. The original
    4.2.20(d) approximation and the exact dense-class theorem
    give the Hausdorff almost-everywhere compact-current limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormDiffeomorphismUP
  InnerNorm InnerMetric HilbertFormCompactness LipschitzUP SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentProperSupport
  CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentLipschitzCompactImage FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  RectifiableCurrentPushforward PolyhedralCurrentAlgebra
  PolyhedralConvexCellDefinitions
  OrientedConvexCellsPolyhedral SubmanifoldDiffeomorphismCurrentProper
  CurrentTangentPolyhedralApproximation CurrentTangentDiffeomorphicCell
  CurrentTangentDiffeomorphicGerm CurrentTangentPolyhedralImagePassage
  CurrentTangentStatement CurrentTangentApproximationPassage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentCompactEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Flat := (@is_locally_flat_current R h2 n m Full hFull).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Im := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation Proper T f :=
  (@is_current_proper_on_support R h2 n n m Full hFull Full T f Im).
Local Notation Push f hf T hT hp := (@CurrentLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f Im hf T hT hp).
Local Notation Push0 f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f Im hf T hT).
Local Notation Almost T hT := (@current_has_original_tangent_limit_almost
  R h2 n m T hT).
Hypothesis hmn : (m <= n)%N.

(** Source for [current_tangent_compact_endpoint]:
    The compact case of Federer 4.3.17(1) with the original tangent plane,
    density, and orientation, and the original local flat topology on its
    actual rescalings. This supports Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_compact_endpoint (T : C) (hT : Rep T) :
  Rect T -> Almost T hT.
Proof.
move=> hTR.
apply: (@current_tangent_compact_approximation_passage R h2 n m
  (ltn0Sn j) T hT hTR)=> delta hd.
have [P [f [g [hg [hPF [[K hK] [hD [hBounds hM]]]]]]]] :=
  @current_tangent_polyhedral_image_mass_approximation R h2 n m T delta hTR hd.
have hG := norm_diffeomorphism_symmetric hD.
have hGP Q : Proper Q g.
  have hImage : @norm_diffeomorphism_maps R X X NX NX hNX hNX Full Full
      g f 1 hG = Im := Prop_irrelevance _ _.
  rewrite -hImage.
  exact: (@submanifold_diffeomorphism_current_proper R h2 n m
    Full Full hFull g f hG Q).
have hInj : injective g.
  apply: (can_inj (g := f))=> x.
  exact: (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX Full Full
    g f 1 hG x Logic.I).
have hIC := @integral_polyhedral_current_is_integral R h2 n m Full hFull P
  (ex_intro _ K hK).
have hR := integral_current_is_rectifiable hIC.
have hPL : Flat P := locally_integral_flat_current_is_locally_flat
  (locally_rectifiable_current_is_integral_flat
    (global_rectifiable_current_is_local hR)).
pose S := Push g hg P hPL (hGP P).
have eS : S = Push0 g hg P hPF := @current_lipschitz_pushforward_compact
  R h2 n n m Full Full hFull hFull g Im hg P hPL (hGP P) hPF.
have hSR : Rect S.
  rewrite eS.
  have [L hL] := hR.
  exists (@current_lipschitz_compact_image R n n Full Full hFull g Im hg L).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m Full Full
    hFull hFull g Im hg L P hPF hL).
have hS := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hSR).2.
exists S,hS; split; first exact hSR.
split; first by rewrite eS.
have hCellFlat Q (q : nat) (hQ : @is_oriented_convex_cell R h2 n m Q) :
    Flat (q%:R *: Q).
  apply: current_tangent_image_scale_flat.
  have hQPoly := @oriented_convex_cell_integral_polyhedral R h2 n m Q hQ.
  have hQI := integral_polyhedral_current_is_integral hQPoly.
  exact: locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat
      (global_rectifiable_current_is_local (integral_current_is_rectifiable
      hQI))).
have h2R : 0 < (2 : R) by rewrite ltr0n.
have hLip : @is_metric_lipschitz_bound R IT IT Full g 2.
  split; first exact: ltW h2R.
  by move=> x y _ _; rewrite !inner_metric_distanceE; exact: (hBounds x y).2.
apply: (@current_tangent_polyhedral_image_passage R h2 n j g 2 hg hLip hInj
  hGP K P hK hPL hS hSR hCellFlat).
apply: (@current_tangent_diffeomorphic_cell R h2 n j hmn g f hG 2 2
  h2R h2R (fun x y => (hBounds x y).2) (fun x y => (hBounds x y).1) hg hGP).
Qed.
End CurrentTangentCompactEndpoint.
