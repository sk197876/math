(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.18, p. 375,
    and 4.1.30, p. 388: a literal
    compact summable multivector field has a representative
    in the existing opaque Omega space on R^n.
    This is an existence proof using the earlier
    abstract field carrier, not a new definition of Omega. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms
  CurrentVectorCompleteness CurrentDomain IsotropyGroupTopology EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure EuclideanFullDomainCompactFunctions
  EuclideanOpenDomainMeasure MeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialFunctionExtensionUP PushforwardMeasurableFunctions TotalVectorNormIntegrability
  TotalVectorIntegralDomination CompactSummableFieldRepresentation
  CompactSummableMultivectors CompactSummableMultivectorAmbient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_summable_multivector_raw_exists]: the actual
    Omega representative needed for the one-chart density
    in 4.1.30, p. 388. Every original
    field value, its compact carrier and its
    exact L1 size are preserved, in all degrees. *)
Theorem compact_summable_multivector_raw_exists (R:realType)
    (h2:(1+1:R)!=0) n m
    (raw:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R n)) (b:R):
  @compact (inner_metric_space (@euclidean_inner_productP R n)) C->
  (forall x,~C x->raw x=0)->
  is_measure_measurable_function (@euclidean_lebesgue_measure R n)
    (partial_function_total (fun x=>(raw x:real_norm_metric_space
      (@current_vector_mass_real_norm R h2 n m))))->
  is_measure_integral (@euclidean_lebesgue_measure R n)
    (real_total_integrand (fun x=>@current_vector_mass R h2 n m (raw x))) b%:E->
  let Full:=(fun _ : R_n R n=>True) in
  let hFull:=(fun (x:R_n R n) (_:True)=>norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x) in
  exists zeta:@compact_summable_multivector_space R h2 n m Full hFull,
    (forall x,@compact_summable_multivector_ambient_value R h2 n m Full hFull zeta x=raw x) /\
    @compact_summable_multivector_size R h2 n m Full hFull zeta=b.
Proof.
move=>hC hOff hMeas hIntegral Full hFull.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose IT:=inner_metric_space (@euclidean_inner_productP R n).
pose NT:=real_norm_metric_space hNX.
pose FT:=current_domain R n Full.
pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose alpha:=@euclidean_open_domain_measure R n Full.
pose hAlpha:=(@euclidean_open_domain_measure_laws R n Full hFull).1.
pose Leb:=@euclidean_lebesgue_measure R n.
pose embed:=@euclidean_full_domain_point R n.
pose g:=fun x:FT=>(raw (set_val x):real_norm_metric_space hVN).
have hPull:is_measure_measurable_function Leb
    (partial_function_precompose embed (partial_function_total g)).
  exact:hMeas.
have hGMeas:=@pushforward_function_measurable_from_composition R X FT
  (real_norm_metric_space hVN) Leb embed (partial_function_total g) hPull.
rewrite -euclidean_full_domain_measure_image in hGMeas.
have hNorm:=@euclidean_full_domain_real_integral R n (fun x=>VN (raw x)) b%:E hIntegral.
have hLone:=@total_vector_lone_from_norm_integral R FT V VN hVN alpha hAlpha g b
  (@current_multivector_mass_separable R h2 n m) hGMeas hNorm.
have hEmbed:continuous (fun x:IT=>embed x).
  apply:(@set_type_continuous_into NT Full IT embed).
  exact:(@euclidean_distribution_inner_to_norm R n).
pose K:set FT:=embed @` C.
have hK:compact K:=continuous_compact (continuous_subspaceT hEmbed) hC.
have hGOff:forall x y,partial_function_graph (partial_function_total g) x y->~K x->y=0.
  move=>x y hValue hx;change (g x=y) in hValue.
  rewrite -hValue;apply:hOff=>hCx;apply:hx.
  exists (set_val x);first exact:hCx.
  apply:val_inj;reflexivity.
have[zeta [hExtend [_ [_ [_ hSize]]]]]:=@compact_summable_partial_field_representative
  R FT V VN hVN alpha hAlpha (partial_function_total g) hLone.2.1 hLone.2.2.1 K hK hGOff.
have hValues x:@compact_summable_multivector_value R h2 n m Full hFull zeta x=g x.
  exact:(@hExtend x (g x) (erefl (g x))).
exists zeta;split.
- move=>x.
  have hInside:=@compact_summable_multivector_ambient_inside R h2 n m Full hFull
    zeta (embed x).
  change (@compact_summable_multivector_ambient_value R h2 n m Full hFull zeta
    (set_val (embed x))=raw (set_val (embed x))).
  by rewrite hInside hValues.
- have hValue:=@total_vector_lone_norm_value R FT V VN hVN alpha hAlpha g b hGMeas hNorm.
  rewrite hValue in hSize;exact:esym (EFin_inj hSize).
Qed.
