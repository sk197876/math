(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    independent laws for a real density on
    one compact injective parameter chart. Its image
    density equation and original tangent domain are
    specified before existence and opaque selection. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanLinearMaps
  Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps ExteriorNorm EuclideanLinearJacobian CurrentCoefficientNorms
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  MeasureAlmostUP MeasureRestriction HausdorffMeasure EuclideanLebesgueDimensions MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChartDensityUP.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables m n:nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable lambda:R.
Variable W:set Y.
Variable C:set X.
Variable f:X->Y.
Variable xi:Y->exterior_power Y m.
Variable b:R.

(** Source for [rectifiable_chart_density_good]: the exact
    actual-differential, tangent and density identities at
    one good parameter in 4.1.30, p. 388. *)
Definition rectifiable_chart_density_good
    (zeta:@compact_summable_multivector_space R h2 m m Full hFull) (a:X):Prop:=
exists D:Hom X Y,
        has_norm_differential NX NY setT f a D /\ injective D /\
        measure_approximate_tangent_cone hNY (measure_restrict H W) m (f a)=range D /\
        exterior_power_map (hom_as_linear D) m
          (@compact_summable_multivector_ambient_value R h2 m m Full hFull zeta a)=
          euclidean_linear_jacobian m D*:xi (f a) /\
        @current_vector_mass R h2 m m
          (@compact_summable_multivector_ambient_value R h2 m m Full hFull zeta a)=
          exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) (xi (f a)).

(** Source for [is_rectifiable_chart_density]: the source density
    zeta in the first and second transfer
    displays of 4.1.30, p. 388. The
    actual approximate tangent and the original current
    coefficient norms are retained; no integer length
    or normality premise is built into the predicate. *)
Record is_rectifiable_chart_density
    (zeta:@compact_summable_multivector_space R h2 m m Full hFull):Prop:={
  (** Source: the one-chart source is zero off
      the original compact parameter set, 4.1.30, p. 388. *)
  rectifiable_chart_density_outside:forall a,~C a->
    @compact_summable_multivector_ambient_value R h2 m m Full hFull zeta a=0;
  (** Source: all source transfer identities use actual
      Df and the actual tangent plane, 4.1.30, p. 388. *)
  rectifiable_chart_density_transfer:
    measure_almost_everywhere_on (@euclidean_lebesgue_measure R m) C
      (rectifiable_chart_density_good zeta);
  (** Source: finite L1 size in the compact
      one-chart reduction, 4.1.30, p. 388, from 2.10.11. *)
  rectifiable_chart_density_size:
    @compact_summable_multivector_size R h2 m m Full hFull zeta<=lambda^+m*b
}.
End ChartDensityUP.
