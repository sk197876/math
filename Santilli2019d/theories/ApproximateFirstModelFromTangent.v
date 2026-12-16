(** Santilli (2019), Remark 3.16, p. 1030. An approximate tangent
    plane with the directional lower mass of a rectifiable chart
    gives the order-one candidate. Remark 3.10 makes the lower
    bounds uniform on the base plane. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP ContinuousEqualizerClosed RectangularEuclideanContinuity Hom Bilinear
  GrassmannSubspaces ModuleQuotient SubspaceCarrier PolynomialFunctions
  MetricClosedBalls CoveringFamilyUP HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureApproximateTangentUP.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximatePlaneModel
  ApproximateLowerTangentBalls ApproximateTangentNormalTails ApproximateTangentTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateFirstModelFromTangent.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m) (dim : (m <= n)%N).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hQ := (orthogonal_projector_perp_is_orthogonal_projector dim hS).
Local Notation P := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hQ)).
Local Notation V := (subspace_space P).
Local Notation Z := (subspace_space W).
Variables (A : set X) (a : X).
Local Notation A0 := ((fun x : X => (x-a:X)) @` A).
Local Notation mu := (measure_restrict H A0).
Local Notation C := (@santilli_3_8_cylinder R n m T).

Theorem santilli_3_16_first_model_of_tangent :
  (0 < m)%N ->
  measure_approximate_tangent_cone hN (measure_restrict H A) m a = [set v : X | P v] ->
  (forall v, P v -> forall e, 0 < e -> exists delta c : R, 0 < delta /\ 0 < c /\
    forall r, 0 < r <= delta -> ((c*r^+m)%:E <= mu (@metric_open_ball R X (r*:v) (e*r)))%E) ->
  @santilli_3_8_candidate R n m T dim A a 1 0 (0:PolynomialFunction V Z).
Proof.
move=> m0 tangent directional.
have tangent0 : measure_approximate_tangent_cone hN mu m (0:X) = [set v : X | P v].
  by rewrite -(@santilli_3_14_translate_approximate_tangent R n m A a).
have measure_H := @hausdorff_measure_is_measure R X m.
have measure_mu := measure_restrict_is_measure measure_H A0.
have P0 : P 0.
  by apply: (orthogonal_projector_imageE hS 0).2; exists 0; rewrite (lin0 (hom_linear S)).
have closed_P : closed [set v : X | P v].
  have fixed : [set v : X | P v] = [set v : X | S v=v].
    apply/seteqP; split=> v.
    - move=> on_plane; have [w eq] := (orthogonal_projector_imageE hS v).1 on_plane.
      change (S v=v).
      exact (eq_trans (congr1 (fun z => S z) (esym eq))
        (eq_trans (orthogonal_projector_idempotent hS w) eq)).
    move=> fix_v; apply: (orthogonal_projector_imageE hS v).2.
    by exists v.
  rewrite fixed.
  have ident : continuous (fun v : X => v) by move=> v F near.
  exact: (@continuous_equalizer_closed X X (fun v : X => (S v:X)) id (@metric_hausdorff R X)
    (@rectangular_euclidean_linear_continuous R n n (hom_as_linear S)) ident).
have scale_P t x : P x -> P (t*:x).
  move=> on_plane; have [v eq] := (orthogonal_projector_imageE hS x).1 on_plane.
  apply: (orthogonal_projector_imageE hS (t*:x)).2; exists (t*:v); rewrite -eq.
  by rewrite (linZ (hom_linear S)).
have lower := @santilli_3_10_uniform_lower_tangent_balls R n m [set v : X | P v] mu
  P0 closed_P scale_P measure_mu directional.
have cylinder : @santilli_3_8_cylinder_mass R n m T A0.
  move=> e e0.
  have [d [eta [d0 [eta0 mass]]]] := lower e e0.
  exists d,eta; split; first exact d0.
  split; first exact eta0.
  move=> r z /andP[r0 rd] Pz near.
  case: (eqVneq r 0)=> [->|nonzero].
  - have nonzero_m : m != 0%N by rewrite -lt0n.
    by rewrite expr0n (negbTE nonzero_m) mulr0; exact: measure_nonnegative measure_H _.
  have pos : 0 < r by rewrite lt_def nonzero r0.
  have z_r : N z <= r by move: near; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_trans (mass r z (andb_true_intro (conj pos rd)) Pz z_r) _.
  apply: (@measure_mono R X H measure_H).
  move=> w [Aw close]; split; last exact Aw.
  have w_near : N (w-z) < e*r by move: close; rewrite /metric_open_ball /mkset inner_metric_distanceE -opprB inner_normN.
  have [p_bound q_bound] := @allard_projector_nonexpansion R n S
    (orthogonal_projector_idempotent hS) (orthogonal_projector_symmetric hS) (w-z).
  split; first exact: le_lt_trans p_bound w_near.
  exact: le_lt_trans q_bound w_near.
have normal := @santilli_3_16_normal_tails_of_tangent R n m T A0 tangent0.
have model := @santilli_3_16_plane_candidate R n m T dim A0 cylinder normal.
have centre_zero : (fun x : X => x-0) @` A0 = A0.
  apply/seteqP; split=> x; first by move=> [y Ay <-]; rewrite subr0.
  by move=> Ax; exists x=> //; rewrite subr0.
by rewrite /santilli_3_8_candidate centre_zero in model.
Qed.

End ApproximateFirstModelFromTangent.
