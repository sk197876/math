(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    construct the actual Omega density for one
    compact injective chart. The coefficient is real,
    measurable and L1; all tangent and transfer
    laws follow from the original field hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanLinearMaps
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct ExteriorGrading
  FiniteExteriorPowers ExteriorNorm CurrentCoefficientNorms EuclideanTopCurrentMass
  CurrentVectorCompleteness SmoothCompactSet CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorRawExistence
  MeasureUP MeasureIntegralUP SummableRealFunctionUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic MeasurableScalarVectorProduct
  PartialFunctionUP PartialFunctionBasic TotalScalarCutoff HausdorffMeasure
  EuclideanLebesgueDimensions RectifiableCompactChartsUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldNorm RectifiableChartPullbackAlgebra
  RectifiableChartScalarMeasurable RectifiableChartScalarIntegral
  RectifiableChartFieldTransfers RectifiableChartDensityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_chart_density_exists]: existence of
    zeta in the compact injective-chart proof of
    4.1.30, p. 388. The original H^m
    summable simple-tangent field supplies every analytic input;
    membership in Omega and every transfer equation
    are proved rather than assumed. *)
Theorem rectifiable_chart_density_exists (R:realType)
    (h2:(1+1:R)!=0) m n (lambda:R)
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (f:R_n R m->R_n R n) (b:R):
  1<lambda->@is_current_rectifiable_field R h2 n m U K xi->
  is_uniform_compact_rectifiable_chart lambda C f->
  f @` C `<=` current_rectifiable_field_locus xi->
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (real_total_integrand (fun y=>@current_vector_mass R h2 n m (xi y))) b%:E->
  let Full:=(fun _ : R_n R m=>True) in
  let hFull:=(fun (x:R_n R m) (_:True)=>norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) x) in
  exists zeta:@compact_summable_multivector_space R h2 m m Full hFull,
    @is_rectifiable_chart_density R h2 m n lambda
      (current_rectifiable_field_locus xi) C f xi b zeta.
Proof.
move=>hLambda hXi hChart hImage hIntegral Full hFull.
pose X:=R_n R m.
pose VN:=@current_vector_mass R h2 m m.
pose hVN:=@current_vector_mass_real_norm R h2 m m.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose EN:=@exterior_norm R (euclidean_two_nonzero R) (R_n R n)
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m.
pose omega:=e_lambda (@coordinate_basis R m) (ord_tuple m).
have hLambdaPositive:0<lambda:=lt_trans ltr01 hLambda.
have[q [hQ hQPoint]]:=@rectifiable_chart_scalar_measurable_exists R h2 m n
  lambda C f xi hLambdaPositive hChart (current_rectifiable_field_measurable hXi).
have hENIntegral:=@current_rectifiable_field_euclidean_integral R h2 n m U K xi hXi b hIntegral.
have hChoice:h2=euclidean_two_nonzero R:=Prop_irrelevance _ _.
rewrite hChoice in hENIntegral.
have hQBound a:C a->`|q (f a)|<=EN (xi (f a)).
  move=>hA.
  have[D [hD _]]:=@rectifiable_chart_differential_bounds R m n lambda C f hChart a hA.
  exact:(@hQPoint a hA D hD).2.
pose q0:=total_scalar_cutoff C (fun a=>q (f a)).
have[hQ0 [c [hCIntegral hCUpper]]]:=@uniform_compact_chart_scalar_lone R m n
  lambda C f q (fun y=>EN (xi y)) b hLambdaPositive hChart hQ
  (fun y=>exterior_norm_nonnegative _ _ _) hENIntegral hQBound.
pose raw:=fun a:X=>q0 a*:omega.
have hRawMeas:is_measure_measurable_function L
    (partial_function_total (fun a=>(raw a:real_norm_metric_space hVN))).
  apply:(@measurable_scalar_vector_product R X (exterior_power X m)
    VN hVN L hL q0 (fun _=>omega)
    (@current_multivector_mass_separable R h2 m m) hQ0).
  exact (@measurable_total_constant R X (real_norm_metric_space hVN) L hL omega).
have hRawNorm a:VN (raw a)=`|q0 a|.
  have hAtom := @real_seminorm_scale R (exterior_power X m) VN hVN.1 (q0 a) omega.
  have hOmega : VN omega = 1 := @euclidean_top_current_vector_mass_one R h2 m.
  change (VN (q0 a *: omega) = `|q0 a|).
  by rewrite hAtom hOmega mulr1.
have hRawIntegral:is_measure_integral L (real_total_integrand (fun a=>VN (raw a))) c%:E.
  have hEq:(fun a=>VN (raw a))=(fun a=>`|q0 a|):=funext hRawNorm.
  by rewrite hEq.
have hRawOff a:~C a->raw a=0.
  move=>hA;by rewrite /raw /q0 total_scalar_cutoff_off // scale0r.
have[zeta [hValues hSize]]:=@compact_summable_multivector_raw_exists R h2 m m
  raw C c (rectifiable_chart_compact hChart) hRawOff hRawMeas hRawIntegral.
exists zeta;constructor.
- move=>a hA;rewrite hValues;exact:hRawOff a hA.
- apply:(@rectifiable_chart_field_transfers_almost R h2 m n lambda U K xi C f
    (@compact_summable_multivector_ambient_value R h2 m m Full hFull zeta)
    hLambda hXi hChart hImage)=>a hA D hD.
  rewrite hValues /raw /q0 (total_scalar_cutoff_on _ hA).
  by rewrite (@hQPoint a hA D hD).1.
- by rewrite hSize.
Qed.
