(** Federer (1969), 4.5.9(26), (30), pp. 484–486. The
    boundary density is the negative contraction of
    the unit top vector by the weak gradient covector.
    Its mass is the gradient norm used in 4.5.15, p. 511. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP
  NormBoundedLinearTopology GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm InnerProductUP CoordinateProjection FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  OneFormIdentification OneCovectorInterior EuclideanTopCurrentMass LaplacianRadialProfile
  CurrentCoefficientNorms CurrentDensityUP CurrentSummableDensityLocal
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureIntegralUP MeasurableFunctionUP MeasurableTotalBasic TopologicalBorel BorelFunctionBasic
  RealMetricBackground PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  SubgraphProjectedMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyWeakGradient.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation VN d := (@current_vector_mass R h2 n d).
Local Notation hVN d := (@current_vector_mass_real_norm R h2 n d).
Local Notation WT d := (real_norm_metric_space (hVN d)).
Local Notation L := (real_line_metric R).

(** Source for [subgraph_morrey_boundary_gradient]:
    the negative covector contraction from the
    derivative formula of Federer 4.5.9(26)(I)–(III),
    p. 484, with the boundary signs in (27), (28),
    p. 485. Here the Euclidean inner product identifies
    each gradient vector with its covector. *)
Definition subgraph_morrey_boundary_gradient : Hom X (exterior_power X j).
Proof.
apply: (@HomMap R X (exterior_power X j)
  (fun w => -positive_one_covector_interior h2 top (one_form (inner_functional w)))).
apply/asboolP=> c v w.
have e : inner_functional (c*:v+w) = c*:inner_functional v+inner_functional w.
  apply: hom_ext=> x.
  change (euclidean_inner_product (c*:v+w) x =
    c*euclidean_inner_product v x+euclidean_inner_product w x).
  by rewrite (bilDl (inner_bilinear ip)) (bilZl (inner_bilinear ip)).
rewrite e one_form_linear ((@positive_one_covector_interior_bilinear R h2 X j).2 top).
by rewrite opprD scalerN.
Defined.
Local Notation B := subgraph_morrey_boundary_gradient.

(** Source for [subgraph_morrey_boundary_gradient_mass]:
    the norm of the contraction of the unit top vector
    in Federer 1.7.8, p. 34, as used in the calculation
    of 4.5.9 on pp. 486–487. The exterior sign has
    no effect on mass. *)
Lemma subgraph_morrey_boundary_gradient_mass (w : X) : VN j (B w) = N w.
Proof.
have h := @subgraph_projected_contraction_mass_square R h2 j (inner_functional w).
have e : (VN j (B w))^+2 = (N w)^+2.
  rewrite /B /= (real_seminorm_negate (hVN j).1) h (inner_norm_sqr ip) inner_self_coordinates.
  apply: eq_bigr=> i _.
  change ((euclidean_inner_product w (@coordinate_basis R n i))^+2 = (w i)^+2).
  by rewrite euclidean_inner_basis.
have hV := real_seminorm_nonnegative (hVN j).1 (B w).
have hW := inner_norm_nonnegative ip w.
apply/eqP; rewrite eq_le; apply/andP; split.
- by rewrite -(ler_sqr hV hW) e.
- by rewrite -(ler_sqr hW hV) e.
Qed.

(** Source for [subgraph_morrey_height_density_integrable]:
    the ordinary scalar top current of Federer 4.5.9,
    p. 482, with summable mass |f| by 4.1.7, p. 358. *)
Lemma subgraph_morrey_height_density_integrable (f : X -> R) :
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (f x : L))) ->
  is_measure_summable Leb (real_total_integrand f) ->
  @is_locally_integrable_current_density R h2 n n Leb (fun x => f x *: top).
Proof.
move=> hf hSum.
have [z hz] := @summable_real_absolute R XT Leb hm f hSum.
have hMeas := @measurable_total_borel_postcomposition R XT L (WT n) Leb hm
  (fun x => (f x : L)) (fun t => (t*:top : WT n)) hf
  (continuous_borel_function (@real_norm_metric_scalar_orbit_continuous R
    (exterior_power X n) (VN n) (hVN n) top)).
have e : (fun x => VN n (f x*:top)) = (fun x => `|f x|).
  by apply: funext=> x; rewrite (real_seminorm_scale (hVN n).1)
    euclidean_top_current_vector_mass_one mulr1.
apply: (@current_summable_density_locally_integrable R h2 n n Leb hm
  (@euclidean_distribution_measure_open R n) (fun x => f x*:top) z hMeas).
by rewrite e.
Qed.

(** Source for [subgraph_morrey_gradient_density_integrable]:
    the summable gradient supplies the boundary density
    from 4.5.9(30)(III), p. 485. Its mass is precisely
    the scalar integrand of 4.5.15, p. 511. *)
Lemma subgraph_morrey_gradient_density_integrable (G : X -> X) :
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (G x : XT))) ->
  is_measure_summable Leb (real_total_integrand (fun x => N (G x))) ->
  @is_locally_integrable_current_density R h2 n j Leb (fun x => B (G x)).
Proof.
move=> hG [z hz].
have hBound : norm_bounded_linear N (VN j) B.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite subgraph_morrey_boundary_gradient_mass mul1r.
have hCont := @norm_bounded_linear_continuous R X (exterior_power X j) N (VN j)
  hN (hVN j) B hBound.
have hMeas := @measurable_total_borel_postcomposition R XT XT (WT j) Leb hm G
  (fun t => (B t : WT j)) hG (continuous_borel_function hCont).
apply: (@current_summable_density_locally_integrable R h2 n j Leb hm
  (@euclidean_distribution_measure_open R n) (fun x => B (G x)) z hMeas).
by rewrite (funext (fun x => subgraph_morrey_boundary_gradient_mass (G x))).
Qed.
End SubgraphMorreyWeakGradient.
