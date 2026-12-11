(** Federer (1969), 4.2.26, p. 427: "if M^nu(T) < oo, then for every
    approximating sequence of currents R_i as above the corresponding
    sequence of Daniell integrals ||R_i|| on K(U) converges weakly (see
    2.5.19) to a Daniell integral ||T||^nu".  The Daniell integral
    ||R_i|| on K(U) is [nu_variation_daniell] (the integral with
    respect to the variation measure of R_i, 4.1.7).  Following
    Federer, the convergence of ||R_i||(f) for f in K(U) is reduced to
    Lipschitzian f ([federer_4_2_26_lipschitz_density]) and to
    [federer_4_2_26_variation_limit], using the eventual bound
    M(R_i) <= M^nu(T) + 1.  The limit is linear and monotone, hence a
    Daniell integral (2.5.14 form, [monotone_compact_support_linear_
    daniell]).  Endpoint: [federer_4_2_26_weak_variation_limit]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet CurrentDomain
  CurrentDomainGeometry SubtypeCompactHausdorff CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentMassRepresentation
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuRealLimits FlatChainsModNuVariationLimit
  FlatChainsModNuLipschitzDensity.
From Federer Require Import MeasureUP RadonMeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm PartialFunctionUP PartialFunctionBasic
  MeasureStepIntegralIdentification VectorDaniellPairingMeasurability
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactUniformNorm
  UniformFunctionNormUP UniformFunctionNorm RadonCompactScalarIntegral
  RealIntegralFunctionalUP RealIntegralFunctional MonotoneDaniellIntegralUP
  FunctionLatticeUP VectorFunctionLattice FunctionLatticeSeminormUP
  LatticeAdditiveFunctional MonotoneCompactSupportFunctional
  DaniellSpaceWeakTopology ExtendedRealOrderLimit RealErrorOrderLimit
  ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

Section NuWeakVariation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation KU:=(@compactly_supported_continuous_functions R UT).

Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variable Rs:nat->C m.
Variable hRr:forall i,reprC m (Rs i).
Variable hDr:forall i,reprC m (Rs i.+1-Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.
Local Notation mu i:=(@NormalisedCurrent.measure R h2 n m U hU (Rs i)
  (hRr i)).

(** Source for [nu_variation_measure]: Federer 4.2.26, p. 427, "the
    corresponding sequence of Daniell integrals ||R_i|| on K(U)";
    supporting lemma: ||R_i|| is a measure (4.1.7). *)
Lemma nu_variation_measure i:is_measure (mu i).
Proof.
exact:(distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (Rs i) (hRr i)))).
Qed.

(** Source for [nu_variation_radon]: Federer 4.2.26, p. 427, as for
    [nu_variation_measure]: ||R_i|| is a Radon measure (4.1.7). *)
Lemma nu_variation_radon i:is_radon_measure (mu i).
Proof.
exact:(distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (Rs i) (hRr i)))).
Qed.

(** Source for [nu_variation_daniell]: Federer 4.2.26, p. 427, "the
    corresponding sequence of Daniell integrals ||R_i|| on K(U)".
    Definition: f |-> int f d||R_i|| on K(U) (2.5.1, 4.1.7). *)
Definition nu_variation_daniell i:(UT->R)->R:=
  @radon_compact_integral R UT (mu i) (nu_variation_measure i)
    (nu_variation_radon i).

(** Source for [nu_variation_daniell_laws]: Federer 4.2.26, p. 427, as
    for [nu_variation_daniell]: its values are the integrals. *)
Lemma nu_variation_daniell_laws i f:KU f->
  is_measure_integral (mu i) (real_total_integrand f)
    (nu_variation_daniell i f)%:E.
Proof.
exact:(@radon_compact_integral_laws R UT (mu i) (nu_variation_measure i)
  (nu_variation_radon i) f).
Qed.

(** Source for [nu_variation_daniell_cauchy]: Federer 4.2.26, p. 427,
    "Since ||R_i||(U) -> M^nu(T) < oo it suffices to show that for every
    Lipschitzian real valued function u on U the sequence of numbers
    ||R_i||(u) converges".  Proof detail supplied: for f in K(U),
    |f - u| <= e1 on U with u Lipschitzian
    ([federer_4_2_26_lipschitz_density]), ||R_i||(u) converges
    ([federer_4_2_26_variation_limit], with a < u < b on K from the
    bound of f), and |||R_i||(f) - ||R_i||(u)| <= e1 M(R_i) <=
    e1 (M^nu(T) + 1) eventually; hence ||R_i||(f) is a Cauchy
    sequence. *)
Lemma nu_variation_daniell_cauchy f:
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->KU f->
  forall e:R,0<e->exists N:nat,forall i j,(N<=i)%N->(N<=j)%N->
    `|nu_variation_daniell i f-nu_variation_daniell j f|<e.
Proof.
move=>happ hMT hf e he.
have [hRI [_ [_ [hMup _]]]]:=happ.
have hMTf:Mnu m T \is a fin_num by rewrite ge0_fin_numE ?nu_mass_ge0.
have hT0:0<=fine (Mnu m T) by exact/fine_ge0/nu_mass_ge0.
have [N0 hN0]:=hMup 1 ltr01.
pose B:=fine (Mnu m T)+1.
have hB0:0<B by rewrite /B; lra.
have hRfin i:M m (Rs i) \is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact:(rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hRI i))).
have hMB i:(N0<=i)%N->fine (M m (Rs i))<=B.
  by move=>hi; rewrite -lee_fin fineK // /B EFinD fineK //; exact:hN0.
pose e1:=e/4/B.
have he4:0<e/4 by rewrite divr_gt0.
have he1:0<e1 by rewrite /e1 divr_gt0.
have he1B:e1*B = e/4 by rewrite /e1 divfK // gt_eqF.
have [v [hv hfv]]:=federer_4_2_26_lipschitz_density hU hf he1.
have hN:=compact_support_uniform_norm_specification hf.
set Mf:=compact_support_uniform_norm f in hN.
have hfb y:`|f y|<=Mf:=uniform_function_norm_bound hN y.
have hMf0:=uniform_function_norm_nonnegative hN.
pose a:=-(Mf+e1+1).
pose b:=Mf+e1+1.
have hab:a<b by rewrite /a /b; lra.
have hu x:smooth_compact_carrier K x->a<v x<b.
  move=>hx; have hxU:=smooth_compact_in_domain K _ hx.
  pose y:UT:=exist _ x (mem_set hxU).
  have:=hfv y; have:=hfb y; rewrite /= !ler_norml=>/andP[k1 k2] /andP[k3 k4].
  by apply/andP; split; rewrite /a /b; lra.
have [J [_ [_ [_ [[c hc] hlim]]]]]:=
  federer_4_2_26_variation_limit hv hKC hRr hDr hT hTK happ hMT hu hab.
have hcl:=nu_order_limit_eps (hlim c hc).
have hdiff i:(N0<=i)%N->`|nu_variation_daniell i f-c i|<=e/4.
  move=>hi; have hm:=nu_variation_measure i.
  have hsub:=real_total_integral_subtract hm (nu_variation_daniell_laws i hf)
    (hc i).
  have hmass:mu i setT=(fine (M m (Rs i)))%:E.
    by rewrite -(@current_represented_mass_total R h2 n m U hU (Rs i) (hRr i))
      fineK.
  have hcst:is_measure_integral (mu i) (real_total_integrand (fun _:UT=>e1))
      (e1*fine (M m (Rs i)))%:E.
    apply:(measure_integral_graph_equivalent _
      (finite_measure_constant_integral hm e1 hmass))=>x z.
    by rewrite real_total_integrand_graph; exact:iff_refl.
  have [d [hd hdb]]:=real_total_dominated_integral hm hsub.1 hcst hfv.
  have [hd']:=measure_integral_unique hd hsub.
  rewrite hd' in hdb; apply:(le_trans hdb).
  by rewrite -he1B ler_wpM2l ?(ltW he1) ?hMB.
have [N1 hN1]:=hcl _ he4.
exists (maxn N0 N1)=>i j hi hj.
have:=hdiff i (leq_trans (leq_maxl _ _) hi).
have:=hdiff j (leq_trans (leq_maxl _ _) hj).
have:=hN1 i (leq_trans (leq_maxr _ _) hi).
have:=hN1 j (leq_trans (leq_maxr _ _) hj).
rewrite !ler_norml !ltr_norml.
move=>/andP[k1 k2] /andP[k3 k4] /andP[k5 k6] /andP[k7 k8].
by apply/andP; split; lra.
Qed.

(** Source for [nu_weak_variation_limit]: Federer 4.2.26, p. 427, "to
    a Daniell integral ||T||^nu".  Definition: the pointwise limit of
    ||R_i||(f) for f in K(U) (0 where there is no limit). *)
Definition nu_weak_variation_limit (f:UT->R):R:=
  xget 0 [set l:R|lim_eps (fun i=>nu_variation_daniell i f) l].

(** Source for [nu_weak_variation_limitP]: Federer 4.2.26, p. 427,
    "the corresponding sequence of Daniell integrals ||R_i|| on K(U)
    converges weakly": supporting lemma: ||R_i||(f) -> ||T||^nu(f) for
    f in K(U). *)
Lemma nu_weak_variation_limitP f:
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->KU f->
  lim_eps (fun i=>nu_variation_daniell i f) (nu_weak_variation_limit f).
Proof.
move=>happ hMT hf.
have [l hl]:=nu_real_cauchy_limit (nu_variation_daniell_cauchy happ hMT hf).
rewrite /nu_weak_variation_limit; set P:=[set l:R|_].
have /(xgetPex 0) hP:exists l0,P l0 by exists l.
exact:hP.
Qed.

(** Source for [federer_4_2_26_weak_variation_limit]: Federer 4.2.26,
    p. 427, "if M^nu(T) < oo, then for every approximating sequence of
    currents R_i as above the corresponding sequence of Daniell
    integrals ||R_i|| on K(U) converges weakly (see 2.5.19) to a
    Daniell integral ||T||^nu".  Direct formalisation: the limit
    [nu_weak_variation_limit] is a (monotone) Daniell integral on K(U),
    ||R_i||(f) -> ||T||^nu(f) for f in K(U), and ||R_i|| -> ||T||^nu in
    the weak topology of 2.5.19 ([daniell_weak_space]). *)
Theorem federer_4_2_26_weak_variation_limit:
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  is_monotone_daniell_integral KU nu_weak_variation_limit/\
  (forall f,KU f->extended_order_limit
    (fun i=>(nu_variation_daniell i f)%:E) (nu_weak_variation_limit f)%:E)/\
  (fun i=>(nu_variation_daniell i:daniell_weak_space KU)) @ \oo -->
    (nu_weak_variation_limit:daniell_weak_space KU).
Proof.
move=>happ hMT.
have hP f:=@nu_weak_variation_limitP f happ hMT.
have hDm i:is_monotone_daniell_integral KU (nu_variation_daniell i).
  exact:(@real_integral_functional_is_monotone_daniell R UT (mu i)
    (nu_variation_measure i) KU _
    (@compactly_supported_continuous_functions_lattice R UT)
    (nu_variation_daniell_laws i)).
have hlin:is_linear_functional_on_functions KU nu_weak_variation_limit.
  split.
    move=>f g hf hg.
    have hfg:=function_lattice_add
      (@compactly_supported_continuous_functions_lattice R UT) hf hg.
    apply:(nu_eps_unique (hP _ hfg))=>e he.
    have [N hN]:=nu_eps_add (hP _ hf) (hP _ hg) he.
    exists N=>i hi.
    by rewrite (monotone_daniell_integral_add (hDm i) hf hg); exact:hN.
  move=>c f hf.
  have hcf:=(@compact_support_vector_lattice R UT).2.2 c f hf.
  apply:(nu_eps_unique (hP _ hcf))=>e he.
  have [N hN]:=nu_eps_scale c (hP _ hf) he.
  exists N=>i hi.
  have [->]:=measure_integral_unique (nu_variation_daniell_laws i hcf)
    (real_total_integral_scale (nu_variation_measure i) c
      (nu_variation_daniell_laws i hf)).
  exact:hN.
have hmon f g:KU f->KU g->function_le f g->
    nu_weak_variation_limit f<=nu_weak_variation_limit g.
  move=>hf hg hfg; apply:(nu_eps_le _ (hP _ hf) (hP _ hg))=>i.
  exact:(monotone_daniell_integral_monotone (hDm i) hf hg hfg).
have hD:is_monotone_daniell_integral KU nu_weak_variation_limit.
  apply:monotone_compact_support_linear_daniell=>//.
    exact:(set_type_hausdorff (@metric_hausdorff R XT)).
  exact:current_domain_locally_compact hU.
split=>//; split.
  by move=>f hf; exact:real_error_extended_order_limit (hP _ hf).
apply:(proj2 (@daniell_weak_cvg R UT KU _ _ _))=>f hf.
have hc:(fun i=>(nu_variation_daniell i f:R^o)) @ \oo -->
    (nu_weak_variation_limit f:R^o).
  apply/(cvgrPdist_lt _ _).2=>e he.
  have [N hN]:=hP _ hf e he.
  by exists N=>// i hi /=; rewrite distrC; exact:hN.
exact:hc.
Qed.

End NuWeakVariation.
