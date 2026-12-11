(** Federer (1969), 4.2.1, printed p. 395: the literal trapezoid
    coefficient and strict band for the mass estimate
    M<T,u,r+> <= Lip(u) liminf ||T||{r<u<r+h}/h.
    The printed definition of gamma_h is retained literally; the wedge-du
    and modern slice constructions are not substituted for it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingPairing CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableProducts
  CurrentMeasurableSmoothAgreement CurrentScalarBoundaryContraction
  CurrentMassSealed CurrentMassBasic CurrentMassTestBound NormalCurrentsUP
  NormalCurrentFiniteMass CurrentBoundary CurrentBoundarySupport
  CurrentSlicesUP LipschitzUP LipschitzConstant MetricLipschitzComposition
  ContinuousRadonFieldLocalIntegral TotalVectorDominatedLimit
  SmoothedDistributionExistence AmbientLipschitzSmoothingFamily
  SmoothingConvolutionLocalAgreement WeightedConstantVectorIntegral
  CurrentScalarExteriorLipschitzBound MeasureIntegralComparison
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral PositiveRadiusLimits PositiveRadiusLimitBounds
  PositiveRadiusLowerApproximation ExtendedRealOrderLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTrapezoid.
Variable R:realType.

(** Source for [current_slice_trapezoid]: the exact function gamma_h(t)
    in Federer 4.2.1, p. 395, namely
    (|t-r|-|t-r-h|+h)/(2h), with positive h. *)
Definition current_slice_trapezoid (h r t:R):R:=
  (`|t-r| - `|t-r-h| + h)/(2*h).

(** Source for [current_slice_inset_trapezoid]: a parameterised inward
    shift of the same printed gamma_h used to implement the approximation
    on p. 395.  If 2e<h, its transition lies between r+e and r+h-e. *)
Definition current_slice_inset_trapezoid (h e r t:R):R:=
  current_slice_trapezoid (h-2*e) (r+e) t.

(** Source for [current_slice_trapezoid_below]: gamma_h vanishes below the
    breakpoint r in Federer 4.2.1, p. 395. *)
Lemma current_slice_trapezoid_below h r t:0<h->t<=r->
  current_slice_trapezoid h r t=0.
Proof.
move=>hh htr;have ht0:t-r<=0 by lra.
have ht1:t-r-h<=0 by lra.
rewrite /current_slice_trapezoid (ler0_norm ht0) (ler0_norm ht1).
field;lra.
Qed.

(** Source for [current_slice_trapezoid_above]: gamma_h is one above the
    breakpoint r+h in Federer 4.2.1, p. 395. *)
Lemma current_slice_trapezoid_above h r t:0<h->r+h<=t->
  current_slice_trapezoid h r t = 1.
Proof.
move=>hh htr;have ht0:0<=t-r by lra.
have ht1:0<=t-r-h by lra.
rewrite /current_slice_trapezoid !ger0_norm //.
field;lra.
Qed.

(** Source for [current_slice_trapezoid_middle]: the literal affine branch
    of gamma_h on [r,r+h] in Federer 4.2.1, p. 395. *)
Lemma current_slice_trapezoid_middle h r t:0<h->r<=t<=r+h->
  current_slice_trapezoid h r t=(t-r)/h.
Proof.
move=>hh htr;have ht0:0<=t-r by lra.
have ht1:t-r-h<=0 by lra.
rewrite /current_slice_trapezoid (ger0_norm ht0) (ler0_norm ht1).
field;lra.
Qed.

(** Source for [current_slice_trapezoid_between_characteristics]: the
    characteristic-function sandwich stated on p. 395: gamma_h lies
    between the characteristic functions of {t>=r+h} and {t>r}.
    Strict and closed thresholds are kept distinct. *)
Theorem current_slice_trapezoid_between_characteristics h r t:0<h->
  @CharacteristicFunction.value R R [set s|r+h<=s] t <=
    current_slice_trapezoid h r t <=
  @CharacteristicFunction.value R R [set s|r<s] t.
Proof.
move=>hh.
pose hClosed:=@CharacteristicFunction.laws R R [set s|r+h<=s].
pose hStrict:=@CharacteristicFunction.laws R R [set s|r<s].
case:(leP t r)=>htr.
- rewrite current_slice_trapezoid_below //.
  have hNotClosed:~r+h<=t by lra.
  have hNotStrict:~r<t by lra.
  rewrite (characteristic_off_set hClosed hNotClosed)
    (characteristic_off_set hStrict hNotStrict);apply/andP;split;exact:lexx.
- case:(leP (r+h) t)=>hrt.
  + rewrite current_slice_trapezoid_above //.
    have hStrictValue:r<t by lra.
    rewrite (characteristic_on_set hClosed hrt)
      (characteristic_on_set hStrict hStrictValue);apply/andP;split;exact:lexx.
  + have hBounds:r<=t<=r+h by apply/andP;split;lra.
    rewrite current_slice_trapezoid_middle //;clear hBounds.
    have hNotClosed:~r+h<=t by lra.
    have hStrictValue:r<t by lra.
    rewrite (characteristic_off_set hClosed hNotClosed)
      (characteristic_on_set hStrict hStrictValue).
    apply/andP;split.
    - by apply:divr_ge0;lra.
    - by rewrite ler_pdivrMr //;lra.
Qed.

End SliceTrapezoid.

Section CurrentSliceMassGoal.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation XT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T:@current_space R h2 n U hU m.+1.
Hypothesis hNormal:@is_normal_current R h2 n U hU m.+1 T.
Variable r:R.

(** Source for [current_slice_band]: the exact open annular strip
    {x:r<u(x)<r+h} in the right-hand side of the estimate in Federer
    4.2.1, p. 395, represented on the original current domain. *)
Definition current_slice_band (h:R):set UT:=
  [set x|(r<u (set_val x)<r+h)%R].

(**
   Principal declaration, located in [CurrentSliceMassLimit]:

   Theorem current_slice_mass_liminf:
     (@CurrentMass.value R h2 n m U hU
       (@current_slice_plus R h2 n m U hU u hu T hNormal.1.1
         hNormal.1.2 r) <=
       (metric_lipschitz_constant hLip)%:E *
         positive_radius_lower_limit
           (fun h:R=>(@NormalisedCurrent.measure R h2 n m.+1 U hU
             T hNormal.1.1 (current_slice_band h) / h%:E))%E.

   Here hu is the continuity theorem induced by hLip, not an added
   smoothness or compactness hypothesis.  hNormal is the genuine normal
   current hypothesis from the printed statement.  Its projections supply
   integration representability for T and dT; normality, not an extra
   finiteness premise, supplies the first finite measures required for
   decreasing-continuity arguments. *)

(**
   The proof follows printed p. 395 and the public APIs.

   I.  Define gamma_h by current_slice_trapezoid.  Prove the bounds
       characteristic {t>=r+h} <= gamma_h <= characteristic {t>r}, its
       exact 0/(t-r)/1 branches, vanishing of gamma_h-chi_{t>r} outside
       the strip, and the Lipschitz cap 1/h.  The strip is the above
       current_slice_band, not a closed band or a level set.

  II.  Let Q_h be (dT) contracted gamma_h(u) - d(T contracted gamma_h(u)).
       The coefficient contractions use current_measurable_contraction
       and continuous_radon_field_locally_summable.  On smooth scalar chi,
       current_scalar_boundary_contraction reduces the same Q to the
       actual T contracted d chi, with the exact degree transport supplied
       by the theorem.  The sign and transport are not rewritten by hand.

 III.  Prove the sharp auxiliary estimate for a smooth chi:
          M(T|d chi) <= L ||T|| (band)
       whenever the comass of d chi is at most L on the band and d chi=0
       off it.  Use current_mass's supremum over signed unit tests,
       current_measurable_contraction_smooth_agreement, the original
       integral action, the almost-everywhere unit density, and the exact
       characteristic integral for L times the band measure.  The generic
       current_measurable_contraction_lone_bound has only an unspecified
       finite bilinear constant and must not be used for this sharp bound.

  IV.  Construct chi_i approximating gamma_h(u) pointwise uniformly with
       d chi_i=0 outside the open band and Lip(chi_i)/Lip(gamma_h(u))->1.
       Implementation: pre-stretch by current_slice_inset_trapezoid with
       0<e_i<h/2, then apply ambient_lipschitz_smoothing_family_exists at
       a smaller radius.  The respective Lipschitz cap is 1/(h-2e_i).
       Off the strict band the stretched trapezoid is identically 0 or 1
       on whole closed smoothing balls.  Normalization uses
       nonnegative_weighted_constant_vector_integral and continuity gives
       local constancy, hence zero differential; no endpoint-null premise
       is introduced.  differential bounds use
       current_scalar_exterior_lipschitz_bound and the same normalized
       smoothing cap.  This gives exact strict derivative support and the
       printed tendency, without replacing gamma_h.

   V.  First apply current_mass_weak_lower_limit as i grows:
       Q_(chi_i)=T|d chi_i tends weakly to Q_h.  Its cost tends to
          Lip(gamma_h(u)) ||T||(band) <= Lip(u) ||T||(band)/h.
       Then prove Q_h-<T,u,r+> tends to zero by comparing gamma_h(u) with
       char_{u>r}.  The coefficient error is supported in the band and
       bounded by one.  Both variations have finite first measure from
       hNormal, so measure_continuity_above and dominated integral limits
       give the required h->0+ action convergence.  The constants used
       for flat-distance error need not equal one; they vanish in the
       second limit and cannot contaminate the sharp first bound.

  VI.  Apply the mass lower-limit again as h->0+, and obtain
          M<T,u,r+> <= Lip(u) positive_radius_lower_limit
             (fun h=>NormalisedCurrent.measure (band h)/h%:E).
       Use positive_radius_lower_eventual_bound and the finite
       approximation lemmas to retain real, zero, and infinite limits;
       no restriction to a finite liminf or a positive ambient dimension.
 *)
End CurrentSliceMassGoal.
