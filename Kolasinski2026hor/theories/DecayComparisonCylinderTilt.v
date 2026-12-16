(** Kolasiński, Lemma 9.14. Apply the square-root triangle
    inequality to the three projection gaps on the half-size
    cylinder, using the cylinder mass and a bound on the slope. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology realfun normedtype num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerProductUP FiniteCoordinates HomInner EuclideanHomOperator
  RealNormUP NormMetric HomSpaceTopology MetricSubsetBackground EuclideanBallVolume
  InnerNormedTopology FiniteNormContinuity MeasureUP MeasureBasic MeasureRestriction MeasurableFunctionUP ContinuousRadonDensity
  MeasureDensity RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealNormed
  RestrictedFunctionMeasurability.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardImageVarifoldMaps.
From MK2 Require Import Section8TiltMeasures Section8FieldTiltMeasures DecayExcess DecayComparisonTiltNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonCylinderTilt.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation P := (Hom E E).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IPP := (hom_inner_productP IP IP basis).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IPP).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation normalise r e := (fine (mk2_9_8_normalised_excess r k e)).
Variables (V : set GB -> \bar R) (C : set X) (T : GA) (tangent : X -> P).
Local Notation B := (set_val T : P).
Local Notation D := (pi @^-1` C).
Local Notation nu := (measure_restrict V D).

Theorem mk2_9_14_tilt_compare_on_closed_cylinder (r mass_constant L : R) :
  0 < r -> 0 <= mass_constant -> 0 <= L -> is_varifold V -> compact C ->
  continuous (fun x : X => (tangent x:Y)) ->
  (forall x, onorm (tangent x-B) <= L) ->
  (varifold_weight V C <= (mass_constant*(4*r)^+k)%:E)%E ->
  normalise r (mk2_field_squared_tilt tangent V C) <=
  normalise r (mk2_squared_tilt T V C)+(2:R)^+k*Num.sqrt mass_constant*L.
Proof.
move=> r0 massC0 L0 is_V compact_C continuous_tangent slope mass_upper.
have [measure_V radon_V] := is_V.
have measure_nu := measure_restrict_is_measure measure_V D.
have compact_D := @grassmann_bundle_point_proper R n k C compact_C.
pose f (z : GB) := onorm ((set_val z.2 : P)-tangent z.1).
pose g (z : GB) := onorm ((set_val z.2 : P)-B).
pose h (z : GB) := onorm (tangent z.1-B).
have nonnegative q := @hom_operator_norm_nonnegative R E E _ _ IP IP n _ basis q.
have onorm_continuous : continuous (fun q : Y => (onorm q : R^o)).
  apply: (@seminorm_inner_bound_continuous R P _ IPP onorm
    (euclidean_operator_norm_is_norm R n n).1 1 ler01)=> q.
  by rewrite mul1r; exact: (allard_2_2_norm_comparison IP IP basis q).1.
have square_cont (tau : X -> P) (ctau : continuous (fun x : X => (tau x:Y))) :
    continuous (fun z : GB => (onorm ((set_val z.2 : P)-tau z.1))^+2 : R^o).
  exact: (@mk2_field_squared_tilt_weight_continuous R n k tau ctau).
have from_square (w : GB -> R) (w0 : forall z, 0 <= w z) :
    continuous (fun z : GB => (w z)^+2 : R^o) -> continuous (fun z : GB => (w z : R^o)).
  move=> square_w.
  have root (z : GB) : (w z : R^o) = Num.sqrt ((w z)^+2).
    by rewrite sqrtr_sqr ger0_norm.
  under eq_fun do rewrite root.
  exact: (continuous_function_composition square_w (@sqrt_continuous R)).
have f_square : continuous (fun z : GB => (f z)^+2 : R^o) := square_cont tangent continuous_tangent.
have constant_B : continuous (fun _ : X => (B:Y)) by exact: cst_continuous.
have g_square : continuous (fun z : GB => (g z)^+2 : R^o) := square_cont (fun _ => B) constant_B.
have h_cont : continuous (fun z : GB => (h z:R^o)).
  have difference : continuous (fun z : GB => (tangent z.1-B:Y)).
    move=> z; apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]); last exact: cst_continuous.
    exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z) (continuous_tangent (pi z))).
  exact: continuous_function_composition difference onorm_continuous.
have h_square : continuous (fun z : GB => (h z)^+2 : R^o).
  have -> : (fun z : GB => (h z)^+2 : R^o) = (fun z : GB => (h z*h z:R^o)) by apply: funext=> z; rewrite expr2.
  by move=> z; exact: cvgM (h_cont z) (h_cont z).
have measured (w : GB -> R) (cw : continuous (fun z : GB => (w z:R^o))) :=
  real_integrand_measurable_scalar_norm measure_nu
    (measurable_function_for_restricted_measure measure_V D
      (@continuous_radon_density_measurable R GB V measure_V radon_V w cw)).
have [I_f f0] := @mk2_restricted_field_integral R n k V is_V C compact_C _ f_square (fun z => sqr_ge0 (f z)).
have [I_g g0] := @mk2_restricted_field_integral R n k V is_V C compact_C _ g_square (fun z => sqr_ge0 (g z)).
have [I_h _] := @mk2_restricted_field_integral R n k V is_V C compact_C _ h_square (fun z => sqr_ge0 (h z)).
have h_range z : 0 <= h z <= L by rewrite nonnegative; exact: slope.
have bound z : f z <= g z+h z.
  have rearrange : (set_val z.2 : P)-tangent z.1 = ((set_val z.2 : P)-B)+(-(tangent z.1-B)).
    by rewrite opprB addrA subrK.
  rewrite /f rearrange.
  have triangle := hom_operator_norm_add IP IP basis ((set_val z.2 : P)-B) (-(tangent z.1-B)).
  by rewrite (hom_operator_norm_opp IP IP basis) in triangle.
have finite_mass : V D \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_V D)).
  exact: (@radon_compact_finite R GB V radon_V D compact_D).
have total : nu setT = (fine (V D))%:E by rewrite /measure_restrict setIT fineK.
have upper : 0 <= fine (V D) <= mass_constant*(4*r)^+k.
  apply/andP; split; first exact: fine_ge0 (measure_nonnegative measure_V D).
  change (is_true (V D <= (mass_constant*(4*r)^+k)%:E)%E) in mass_upper.
  by move: mass_upper; rewrite -(fineK finite_mass) lee_fin.
have normal_bound := @mk2_9_14_tilt_triangle_normalised R GB nu k r mass_constant L f g h _ _ _
  (fine (V D)) measure_nu total upper r0 massC0 L0 f0 g0 (fun z=>nonnegative _) (fun z=>nonnegative _) h_range
  (measured f (from_square f (fun z=>nonnegative _) f_square))
  (measured g (from_square g (fun z=>nonnegative _) g_square)) (measured h h_cont) I_f I_g I_h bound.
have finite_weight (w : GB -> R) (w0 : forall z, 0 <= w z) (cw : continuous (w : GB -> R^o)) :
    measure_with_density V (real_total_integrand w) D \is a fin_num.
  have nonneg_weight := @continuous_radon_density_nonnegative R GB V measure_V w w0.
  have is_density := measure_with_density_is_measure measure_V nonneg_weight.
  rewrite (ge0_fin_numE (measure_nonnegative is_density _)).
  exact: (@continuous_radon_density_compact_finite R GB V measure_V radon_V w cw D compact_D).
have E_f : (fine (measure_with_density V (real_total_integrand (fun z => (f z)^+2)) D))%:E =
    mk2_field_squared_tilt tangent V C := fineK (finite_weight _ (fun z => sqr_ge0 (f z)) f_square).
have E_g : (fine (measure_with_density V (real_total_integrand (fun z => (g z)^+2)) D))%:E =
    mk2_squared_tilt T V C := fineK (finite_weight _ (fun z => sqr_ge0 (g z)) g_square).
by move: normal_bound; rewrite E_f E_g.
Qed.

End ComparisonCylinderTilt.
