(** Federer (1969), 4.2.26, p. 427: the Daniell integral ||T||^nu
    "satisfies the equations ||T||^nu(U) = M^nu(T), ...".  The total
    mass ||T||^nu(U) of the Daniell integral on K(U) is the supremum of
    ||T||^nu(f) over f in K(U) with f <= 1 (2.5.14); this file proves that
    this supremum equals M^nu(T) and is attained by a cutoff function
    ([federer_4_2_26_weak_variation_total]). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet CurrentDomain
  CurrentDomainGeometry SubtypeCompactHausdorff IsotropyGroupTopology
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassRepresentation CurrentRadonSupport
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuRealLimits FlatChainsModNuWeakVariation
  FlatChainsModNuVariationUnique.
From Federer Require Import MeasureUP RadonMeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableIncreasingLimits RealTotalCharacteristicBounds
  FiniteMeasureBoundedNorm PartialFunctionUP FunctionLatticeUP
  CompactSupportFunctionUP CompactCutoffUP CompactCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

Section NuVariationTotal.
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
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation mu p Y hY:=(@NormalisedCurrent.measure R h2 n p U hU Y hY).

(** Source for [nu_variation_constant_integral]: Federer 4.2.26, p. 427,
    "||T||^nu(U) = M^nu(T)"; supporting lemma: the integral of the
    constant c with respect to ||R_i|| is c M(R_i) = c ||R_i||(U)
    (4.1.7). *)
Lemma nu_variation_constant_integral m (Ys:nat->C m)
    (hY:forall i,reprC m (Ys i)) i (c:R):
  M m (Ys i) \is a fin_num->
  is_measure_integral (mu m (Ys i) (hY i)) (real_total_integrand (fun=>c))
    (c*fine (M m (Ys i)))%:E.
Proof.
move=>hfin.
have hmass:mu m (Ys i) (hY i) setT=(fine (M m (Ys i)))%:E.
  by rewrite -current_represented_mass_total fineK.
have h:=@finite_measure_constant_integral R UT _ (nu_variation_measure hY i)
  _ c hmass.
apply: (measure_integral_graph_equivalent _ h)=>x y.
by rewrite real_total_integrand_graph; split=>hxy; exact: hxy.
Qed.

(** Source for [nu_variation_cutoff_integral]: Federer 4.2.26, p. 427,
    "||T||^nu(U) = M^nu(T), spt ||T||^nu = spt^nu(T)"; supporting
    lemma: if R_i in I_(m,E)(U) and f in K(U) equals c on E, then
    ||R_i||(f) = c M(R_i), because ||R_i|| vanishes off spt R_i c E
    (4.1.7). *)
Lemma nu_variation_cutoff_integral (E:Index) m (Ys:nat->C m)
    (hY:forall i,reprC m (Ys i)) i f (c:R):
  IntgIn E m (Ys i)->KU f->
  (forall y:UT,smooth_compact_carrier E (set_val y)->f y=c)->
  nu_variation_daniell hY i f=c*fine (M m (Ys i)).
Proof.
move=>hI hf hfc.
have hfin:M m (Ys i) \is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact:(rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported hI)).
have h:is_measure_integral (mu m (Ys i) (hY i)) (real_total_integrand f)
    (c*fine (M m (Ys i)))%:E.
  apply: (summable_total_almost_equal_integral (nu_variation_measure hY i)
    (nu_variation_constant_integral hY c hfin)).
  rewrite /measure_almost_everywhere.
  apply: (measure_null_subset (nu_variation_measure hY i) _
    (@current_radon_outside_support_null R h2 n m U hU (Ys i) (hY i))).
  move=>x hx hs; apply: hx; rewrite /= hfc //.
  exact: (rectifiable_current_support
    (integral_current_is_rectifiable_supported hI)) _ hs.
by have [->]:=measure_integral_unique (nu_variation_daniell_laws hY i hf) h.
Qed.

(** Source for [federer_4_2_26_weak_variation_total]: Federer 4.2.26,
    p. 427, "||T||^nu(U) = M^nu(T)".  Direct formalisation, with the
    total mass of the Daniell integral ||T||^nu on K(U) expressed as
    sup {||T||^nu(f): f in K(U), f <= 1}: every such f has
    ||T||^nu(f) <= M^nu(T), and a cutoff f in K(U) with 0 <= f <= 1 and
    f = 1 on K has ||T||^nu(f) = M^nu(T).  Proof detail supplied:
    ||R_i||(f) <= ||R_i||(U) = M(R_i) for f <= 1 (4.1.7), ||R_i||(f) =
    M(R_i) for the cutoff because ||R_i|| vanishes off spt R_i c K, and
    M(R_i) -> M^nu(T). *)
Theorem federer_4_2_26_weak_variation_total (K:Index) m (T:C m)
    (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)):
  GIF m T->(forall x,spt m T x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
  (forall f,KU f->(forall x,f x<=1)->
    ((nu_weak_variation_limit hRr f)%:E<=Mnu m T)%E)/\
  exists f,KU f/\(forall x,0<=f x<=1)/\
    (nu_weak_variation_limit hRr f)%:E=Mnu m T.
Proof.
move=>hT hTK happ hMT.
have hMTf:Mnu m T \is a fin_num by rewrite ge0_fin_numE ?nu_mass_ge0.
have [hI [_ [_ [hM hm]]]]:=happ.
have hRfin i:M m (Rs i) \is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact:(rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (hI i))).
have hone i:is_measure_integral (mu m (Rs i) (hRr i))
    (real_total_integrand (fun=>1)) (fine (M m (Rs i)))%:E.
  by have:=nu_variation_constant_integral hRr 1 (hRfin i); rewrite mul1r.
have hMlim:lim_eps (fun i=>fine (M m (Rs i))) (fine (Mnu m T)).
  apply: nu_fine_eventual_limit.
    by move=>e he; rewrite fineK //; exact: hM.
  by move=>t; rewrite fineK //; exact: hm.
split.
  move=>f hf hf1.
  have hle i:nu_variation_daniell hRr i f<=fine (M m (Rs i)).
    rewrite -lee_fin.
    apply: (measure_integral_monotone (nu_variation_measure hRr i)
      (nu_variation_daniell_laws hRr i hf) (hone i)).
    exact: (real_total_pointwise_order_almost (nu_variation_measure hRr i)
      hf1).
  have hlim:=nu_weak_variation_limit_eps hRr hT hTK happ hMT hf.
  by rewrite -(fineK hMTf) lee_fin; exact: nu_eps_le hle hlim hMlim.
pose KK:=set_val @^-1` smooth_compact_carrier K:set UT.
have hKK:compact KK.
  exact:(@set_type_compact_preimage XT U (smooth_compact_carrier K)
    (smooth_compact_is_compact K) (smooth_compact_in_domain K)).
have hh:hausdorff_space UT.
  exact:(set_type_hausdorff (@metric_hausdorff R XT)).
have hl:locally_compact [set:UT] by exact:current_domain_locally_compact hU.
have [hzK hz01 hz1]:=compact_cutoff_specification R hh hl hKK.
set z:=compact_cutoff _ _ _ _ in hzK hz01 hz1.
exists z; split=>//; split=>//.
have hz i:nu_variation_daniell hRr i z=fine (M m (Rs i)).
  rewrite -[RHS]mul1r.
  exact: (nu_variation_cutoff_integral hRr (hI i) hzK (fun y hy=>hz1 y hy)).
have hlz:=nu_weak_variation_limit_eps hRr hT hTK happ hMT hzK.
have hMz:lim_eps (fun i=>nu_variation_daniell hRr i z) (fine (Mnu m T)).
  move=>e he; have [N hN]:=hMlim e he.
  by exists N=>i hi; rewrite hz; exact: hN.
by rewrite (nu_eps_unique hlz hMz) fineK.
Qed.

End NuVariationTotal.
