(** Federer (1969), 4.2.26, p. 428: "We note that, if T_j in F_m(U) with
    M^nu(T_j) < oo for j = 1, 2, then ||T_1 + T_2||^nu <= ||T_1||^nu +
    ||T_2||^nu" ([federer_4_2_26_variation_measure_subadditive]).  The
    inequality is proved for the Daniell integrals on nonnegative
    f in K(U) by uniform approximation of f by Lipschitzian functions
    u >= e > 0 ([nu_variation_profile_subadditive]), and passes to the
    Radon measures by 2.5.14 (open sets) and outer regularity. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentDomainGeometry SubtypeCompactHausdorff
  IsotropyGroupTopology CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassRepresentation RectifiableCurrentApproximationUP
  RectifiableCurrentBasic IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuBoundaryApprox
  FlatChainsModNuRealLimits FlatChainsModNuVariationLimit
  FlatChainsModNuLipschitzDensity FlatChainsModNuWeakVariation
  FlatChainsModNuVariationUnique FlatChainsModNuVariationMeasure
  FlatChainsModNuVariationProfileSum.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP
  MeasureIntegralUP ProperPushforwardOuterBound MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability FunctionLatticeUP
  CompactSupportFunctionUP RealIntegralFunctionalUP MonotoneDaniellIntegralUP
  CompactOpenContentUP ExtendedRealBoundsUP RadonPositiveCompactOpenContent
  RadonApproximationBounds CompactUniformNorm UniformFunctionNormUP
  UniformFunctionNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

Section CompactDaniellRadonAdd.
Variable R:realType.
Variable X:topologicalType.
Local Notation KX:=(@compactly_supported_continuous_functions R X).
Local Notation phi A:=(compact_daniell_radon_measure A).

(** Source for [compact_daniell_radon_measure_open]: Federer 2.5.14,
    p. 107, "phi(V) = sup {lambda(f): f in K(X), 0 <= f <= 1, spt f c V}
    for open V".  Supporting lemma. *)
Lemma compact_daniell_radon_measure_open (A:(X->R)->R) (V:set X):
  hausdorff_space X->locally_compact [set:X]->
  is_monotone_daniell_integral KX A->open V->
  is_extended_real_supremum [set c|exists f,
    is_compact_open_test_function V f/\c=(A f)%:E] (phi A V).
Proof.
move=>hh hl hA hV.
have [hm [hr hrep]]:=compact_daniell_radon_measureP hh hl hA.
have hc:=radon_positive_compact_open_content hm hr hl
  (F:=A) (fun f hf=>hrep f hf.1).
exact: hc _ hV.
Qed.

(** Source for [compact_daniell_radon_measure_le_add]: Federer 4.2.26,
    p. 428, "||T_1 + T_2||^nu <= ||T_1||^nu + ||T_2||^nu", with 2.5.14,
    p. 107.  Supporting lemma: if A(f) <= A_1(f) + A_2(f) for nonnegative
    f in K(X) and the measures of A_1, A_2 are finite, then the Radon
    measures satisfy phi(B) <= phi_1(B) + phi_2(B) for every B: first
    for open B by the supremum formula, then by outer regularity. *)
Lemma compact_daniell_radon_measure_le_add (A A1 A2:(X->R)->R):
  hausdorff_space X->locally_compact [set:X]->
  is_monotone_daniell_integral KX A->is_monotone_daniell_integral KX A1->
  is_monotone_daniell_integral KX A2->
  (forall f,KX f->(forall x,0<=f x)->A f<=A1 f+A2 f)->
  (phi A1 [set:X]< +oo)%E->(phi A2 [set:X]< +oo)%E->
  forall B,(phi A B<=phi A1 B+phi A2 B)%E.
Proof.
move=>hh hl hA hA1 hA2 hle hf1 hf2.
have [hm [hr _]]:=compact_daniell_radon_measureP hh hl hA.
have [hm1 [hr1 _]]:=compact_daniell_radon_measureP hh hl hA1.
have [hm2 [hr2 _]]:=compact_daniell_radon_measureP hh hl hA2.
have hopen V:open V->(phi A V<=phi A1 V+phi A2 V)%E.
  move=>hV.
  have hs:=compact_daniell_radon_measure_open hh hl hA hV.
  have hs1:=compact_daniell_radon_measure_open hh hl hA1 hV.
  have hs2:=compact_daniell_radon_measure_open hh hl hA2 hV.
  apply: (extended_real_supremum_least hs)=>c [f [hf ->]].
  have h1:((A1 f)%:E<=phi A1 V)%E.
    by apply: (extended_real_supremum_upper hs1); exists f.
  have h2:((A2 f)%:E<=phi A2 V)%E.
    by apply: (extended_real_supremum_upper hs2); exists f.
  apply: (le_trans _ (leeD h1 h2)); rewrite -EFinD lee_fin.
  apply: hle; first exact: hf.1.
  by move=>x; have /andP[]:=hf.2.1 x.
have hfin (A':(X->R)->R) Y:is_measure (phi A')->
    (phi A' [set:X]< +oo)%E->phi A' Y \is a fin_num.
  move=>hm' hf'; rewrite ge0_fin_numE ?(measure_nonnegative hm') //.
  exact: le_lt_trans (measure_mono hm' (@subsetT _ Y)) hf'.
move=>B; apply/lee_addgt0Pr=>e he.
have he2:0<e/2 by rewrite divr_gt0.
have [V1 [hV1 [hBV1 h1]]]:=radon_open_outer_error_bound hm1 hr1 B he2.
have [V2 [hV2 [hBV2 h2]]]:=radon_open_outer_error_bound hm2 hr2 B he2.
have hV:open (V1 `&` V2) by exact: openI.
apply: le_trans (measure_mono hm (fun x hx=>conj (hBV1 x hx) (hBV2 x hx)))
  _.
apply: le_trans (hopen _ hV) _.
apply: le_trans (leeD (measure_mono hm1 (@subIsetl _ V1 V2))
  (measure_mono hm2 (@subIsetr _ V1 V2))) _.
apply: le_trans (leeD h1 h2) _.
rewrite -(fineK (hfin _ B hm1 hf1)) -(fineK (hfin _ B hm2 hf2)) -!EFinD.
by rewrite lee_fin; lra.
Qed.

End CompactDaniellRadonAdd.

Section NuVariationSubadditive.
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
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation KU:=(@compactly_supported_continuous_functions R UT).
Local Notation mu Y hY:=(@NormalisedCurrent.measure R h2 n _ U hU Y hY).

(** Source for [hh]: Federer 2.5.14, p. 107, "X is a locally compact
    Hausdorff space", for X = U; local abbreviation: U is Hausdorff. *)
Let hh:hausdorff_space UT:=set_type_hausdorff (@metric_hausdorff R XT).
(** Source for [hl]: Federer 2.5.14, p. 107, as for [hh]; local
    abbreviation: U is locally compact. *)
Let hl:locally_compact [set:UT]:=current_domain_locally_compact hU.

(** Source for [nu_lipschitz_shift]: Federer 4.2.26, p. 427, "for every
    Lipschitzian real valued function u on U"; supporting lemma: u + c
    is Lipschitzian. *)
Lemma nu_lipschitz_shift (v:X->R) (c:R):
  @is_metric_lipschitz R XT (real_line_metric R) setT v->
  @is_metric_lipschitz R XT (real_line_metric R) setT (fun x=>v x+c).
Proof.
move=>[L [hL [hL0 hb]]]; exists L; split=>//; split=>// x y hx hy.
have:=hb x y hx hy; rewrite !real_line_metric_distanceE=>h.
by rewrite opprD addrACA subrr addr0.
Qed.

(** Source for [nu_variation_daniell_shift_bound]: Federer 4.2.26,
    p. 427, "it suffices to show that for every Lipschitzian ... u";
    supporting lemma: if |f - w| <= e on U, then |||Y_i||(f) - int w
    d||Y_i||| <= e M(Y_i) (4.1.7). *)
Lemma nu_variation_daniell_shift_bound m (Ys:nat->C m)
    (hY:forall i,reprC m (Ys i)) i f (w:X->R) (c e:R):
  KU f->M m (Ys i)\is a fin_num->(forall y:UT,`|f y-w (set_val y)|<=e)->
  is_measure_integral (mu (Ys i) (hY i))
    (real_total_integrand (fun x:UT=>w (set_val x))) c%:E->
  `|nu_variation_daniell hY i f-c|<=e*fine (M m (Ys i)).
Proof.
move=>hf hfin hfw hc.
have hm:=nu_variation_measure hY i.
have hsub:=real_total_integral_subtract hm (nu_variation_daniell_laws hY i hf)
  hc.
have hmass:mu (Ys i) (hY i) setT=(fine (M m (Ys i)))%:E.
  by rewrite -(@current_represented_mass_total R h2 n m U hU (Ys i) (hY i))
    fineK.
have hcst:is_measure_integral (mu (Ys i) (hY i))
    (real_total_integrand (fun _:UT=>e)) (e*fine (M m (Ys i)))%:E.
  apply:(measure_integral_graph_equivalent _
    (finite_measure_constant_integral hm e hmass))=>x z.
  by rewrite real_total_integrand_graph; exact:iff_refl.
have [d [hd hdb]]:=real_total_dominated_integral hm hsub.1 hcst hfw.
have [hd']:=measure_integral_unique hd hsub.
by rewrite hd' in hdb.
Qed.

(** Source for [nu_weak_variation_subadditive_daniell]: Federer 4.2.26,
    p. 428, "||T_1 + T_2||^nu <= ||T_1||^nu + ||T_2||^nu", for the
    Daniell integrals on nonnegative f in K(U).  Supporting lemma (proof
    detail supplied): with |f - v| <= e1, v Lipschitzian (p. 427), the
    Lipschitzian function w = v + 2 e1 satisfies |f - w| <= 3 e1 and
    0 < e1/2 < w on U; [nu_variation_profile_subadditive] compares the
    limits of int w d||Rj_i||, which are within 3 e1 M^nu(T_j) of
    ||T_j||^nu(f). *)
Lemma nu_weak_variation_subadditive_daniell (K1 K2 K3:Index) m
    (T1 T2:C m) (R1 R2 R3:nat->C m) (hr1:forall i,reprC m (R1 i))
    (hr2:forall i,reprC m (R2 i)) (hr3:forall i,reprC m (R3 i)):
  GIF m T1->GIF m T2->
  (forall x,spt m T1 x->Int (smooth_compact_carrier K1) x)->
  (forall x,spt m T2 x->Int (smooth_compact_carrier K2) x)->
  (forall x,spt m (T1+T2) x->Int (smooth_compact_carrier K3) x)->
  (Mnu m T1< +oo)%E->(Mnu m T2< +oo)%E->
  nu_approximating_sequence nu K1 T1 R1->
  nu_approximating_sequence nu K2 T2 R2->
  nu_approximating_sequence nu K3 (T1+T2) R3->
  forall f,KU f->(forall x,0<=f x)->
  nu_weak_variation_limit hr3 f<=
    nu_weak_variation_limit hr1 f+nu_weak_variation_limit hr2 f.
Proof.
move=>hT1 hT2 hTK1 hTK2 hTK3 hMT1 hMT2 happ1 happ2 happ3 f hf hf0.
have [hT3 [_ hMT3]]:=nu_sum_integral_flat hT1 hT2 hTK1 hTK2 hMT1 hMT2.
pose L:=Un (Un K1 K2) K3.
have [CC hLC]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU L.
have hK1 x:smooth_compact_carrier K1 x->Int (smooth_compact_carrier CC) x.
  by move=>hx; apply: hLC; left; left.
have hK2 x:smooth_compact_carrier K2 x->Int (smooth_compact_carrier CC) x.
  by move=>hx; apply: hLC; left; right.
have hK3 x:smooth_compact_carrier K3 x->Int (smooth_compact_carrier CC) x.
  by move=>hx; apply: hLC; right.
have hA1:=nu_weak_variation_limit_eps hr1 hT1 hTK1 happ1 hMT1 hf.
have hA2:=nu_weak_variation_limit_eps hr2 hT2 hTK2 happ2 hMT2 hf.
have hA3:=nu_weak_variation_limit_eps hr3 hT3 hTK3 happ3 hMT3 hf.
have hMl (K:Index) (T:C m) (Rs:nat->C m):
    nu_approximating_sequence nu K T Rs->(Mnu m T< +oo)%E->
    lim_eps (fun i=>fine (M m (Rs i))) (fine (Mnu m T)).
  move=>[_ [_ [_ [hM hm']]]] hMT.
  have hMTf:Mnu m T \is a fin_num by rewrite ge0_fin_numE ?nu_mass_ge0.
  apply: nu_fine_eventual_limit.
    by move=>e he; rewrite fineK //; exact: hM.
  by move=>t; rewrite fineK //; exact: hm'.
have hRfin (K:Index) (T:C m) (Rs:nat->C m):
    nu_approximating_sequence nu K T Rs->forall i,M m (Rs i)\is a fin_num.
  move=>happ i; rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact:(rectifiable_current_finite_mass
    (integral_current_is_rectifiable_supported (happ.1 i))).
pose M1:=fine (Mnu m T1); pose M2:=fine (Mnu m T2).
pose M3:=fine (Mnu m (T1+T2)).
have hM1:lim_eps (fun i=>fine (M m (R1 i))) M1 by exact: hMl _ _ _ happ1 hMT1.
have hM2:lim_eps (fun i=>fine (M m (R2 i))) M2 by exact: hMl _ _ _ happ2 hMT2.
have hM3:lim_eps (fun i=>fine (M m (R3 i))) M3 by exact: hMl _ _ _ happ3 hMT3.
have hM10:0<=M1 by exact/fine_ge0/nu_mass_ge0.
have hM20:0<=M2 by exact/fine_ge0/nu_mass_ge0.
have hM30:0<=M3 by exact/fine_ge0/nu_mass_ge0.
apply/ler_addgt0Pr=>e he.
pose B:=M1+M2+M3+1.
have hB0:0<B by rewrite /B; lra.
pose e1:=e/3/B.
have he3:0<e/3 by rewrite divr_gt0.
have he1:0<e1 by rewrite /e1 divr_gt0.
have he1B:e1*B = e/3 by rewrite /e1 divfK // gt_eqF.
have [v [hv hfv]]:=federer_4_2_26_lipschitz_density hU hf he1.
pose w x:=v x+2*e1.
have hw:=nu_lipschitz_shift (2*e1) hv.
have hfw y:`|f y-w (set_val y)|<=3*e1.
  rewrite /w; have:=hfv y; rewrite !ler_norml=>/andP[k1 k2].
  by apply/andP; split; lra.
have hN:=compact_support_uniform_norm_specification hf.
set Mf:=compact_support_uniform_norm f in hN.
have hfb y:`|f y|<=Mf:=uniform_function_norm_bound hN y.
have hMf0:=uniform_function_norm_nonnegative hN.
pose a:=e1/2; pose b:=Mf+3*e1+1.
have ha:0<a by rewrite /a divr_gt0.
have hab:a<b by rewrite /a /b; lra.
have hu (K:Index) x:smooth_compact_carrier K x->a<w x<b.
  move=>hx; have hxU:=smooth_compact_in_domain K _ hx.
  pose y:UT:=exist _ x (mem_set hxU).
  have:=hfv y; have:=hfb y; have:=hf0 y.
  rewrite /w /= !ler_norml=>h0 /andP[k1 k2] /andP[k3 k4].
  by apply/andP; split; rewrite /a /b; lra.
have [J1 [_ [_ [_ [[c1 hc1] hlim1]]]]]:=federer_4_2_26_variation_limit hw
  hK1 hr1 (nu_approximating_difference_repr happ1) hT1 hTK1 happ1 hMT1
  (hu K1) hab.
have [J2 [_ [_ [_ [[c2 hc2] hlim2]]]]]:=federer_4_2_26_variation_limit hw
  hK2 hr2 (nu_approximating_difference_repr happ2) hT2 hTK2 happ2 hMT2
  (hu K2) hab.
have [J3 [_ [_ [_ [[c3 hc3] hlim3]]]]]:=federer_4_2_26_variation_limit hw
  hK3 hr3 (nu_approximating_difference_repr happ3) hT3 hTK3 happ3 hMT3
  (hu K3) hab.
have hl1:=nu_order_limit_eps (hlim1 c1 hc1).
have hl2:=nu_order_limit_eps (hlim2 c2 hc2).
have hl3:=nu_order_limit_eps (hlim3 c3 hc3).
have hsub:=nu_variation_profile_subadditive hw hK1 hK2 hK3 hT1 hT2 hTK1 hTK2
  hTK3 hMT1 hMT2 happ1 happ2 happ3 ha hab (hu K1) (hu K2) (hu K3) hc1 hc2 hc3
  hl1 hl2 hl3.
have hd1 i:=nu_variation_daniell_shift_bound hf (hRfin _ _ _ happ1 i) hfw
  (hc1 i).
have hd2 i:=nu_variation_daniell_shift_bound hf (hRfin _ _ _ happ2 i) hfw
  (hc2 i).
have hd3 i:=nu_variation_daniell_shift_bound hf (hRfin _ _ _ happ3 i) hfw
  (hc3 i).
have hb3 i:nu_variation_daniell hr3 i f<=c3 i+3*e1*fine (M m (R3 i)).
  by have:=hd3 i; rewrite ler_norml=>/andP[_ k]; lra.
have hb1 i:c1 i+-(3*e1)*fine (M m (R1 i))<=nu_variation_daniell hr1 i f.
  by have:=hd1 i; rewrite ler_norml=>/andP[k _]; lra.
have hb2 i:c2 i+-(3*e1)*fine (M m (R2 i))<=nu_variation_daniell hr2 i f.
  by have:=hd2 i; rewrite ler_norml=>/andP[k _]; lra.
have hle3:=nu_eps_le hb3 hA3 (nu_eps_add hl3 (nu_eps_scale (3*e1) hM3)).
have hle1:=nu_eps_le hb1 (nu_eps_add hl1 (nu_eps_scale (-(3*e1)) hM1)) hA1.
have hle2:=nu_eps_le hb2 (nu_eps_add hl2 (nu_eps_scale (-(3*e1)) hM2)) hA2.
have eB:e1*M1+e1*M2+e1*M3+e1=e/3 by rewrite -he1B /B !mulrDr mulr1.
lra.
Qed.

(** Source for [federer_4_2_26_variation_measure_subadditive]: Federer
    4.2.26, p. 428, "We note that, if T_j in F_m(U) with M^nu(T_j) < oo
    for j = 1, 2, then ||T_1 + T_2||^nu <= ||T_1||^nu + ||T_2||^nu".
    Direct formalisation for the measures ||T||^nu
    ([nu_weak_variation_measure], 2.5.14): for approximating sequences of
    T_1, T_2 and T_1 + T_2 (relative to compact K_1, K_2, K_3 whose
    interiors contain the supports), the inequality holds on every subset
    of U.  Proof detail supplied: [nu_weak_variation_subadditive_daniell]
    and [compact_daniell_radon_measure_le_add]. *)
Theorem federer_4_2_26_variation_measure_subadditive (K1 K2 K3:Index) m
    (T1 T2:C m) (R1 R2 R3:nat->C m) (hr1:forall i,reprC m (R1 i))
    (hr2:forall i,reprC m (R2 i)) (hr3:forall i,reprC m (R3 i)):
  GIF m T1->GIF m T2->
  (forall x,spt m T1 x->Int (smooth_compact_carrier K1) x)->
  (forall x,spt m T2 x->Int (smooth_compact_carrier K2) x)->
  (forall x,spt m (T1+T2) x->Int (smooth_compact_carrier K3) x)->
  (Mnu m T1< +oo)%E->(Mnu m T2< +oo)%E->
  nu_approximating_sequence nu K1 T1 R1->
  nu_approximating_sequence nu K2 T2 R2->
  nu_approximating_sequence nu K3 (T1+T2) R3->
  forall B:set UT,(nu_weak_variation_measure hr3 B<=
    nu_weak_variation_measure hr1 B+nu_weak_variation_measure hr2 B)%E.
Proof.
move=>hT1 hT2 hTK1 hTK2 hTK3 hMT1 hMT2 happ1 happ2 happ3.
have [hT3 [_ hMT3]]:=nu_sum_integral_flat hT1 hT2 hTK1 hTK2 hMT1 hMT2.
have [_ [_ [_ h1]]]:=
  federer_4_2_26_variation_measure_total hr1 hT1 hTK1 happ1 hMT1.
have [_ [_ [_ h2']]]:=
  federer_4_2_26_variation_measure_total hr2 hT2 hTK2 happ2 hMT2.
apply: (compact_daniell_radon_measure_le_add hh hl).
- exact: nu_weak_variation_daniell hr3 hT3 hTK3 happ3 hMT3.
- exact: nu_weak_variation_daniell hr1 hT1 hTK1 happ1 hMT1.
- exact: nu_weak_variation_daniell hr2 hT2 hTK2 happ2 hMT2.
- exact: nu_weak_variation_subadditive_daniell hT1 hT2 hTK1 hTK2 hTK3 hMT1
    hMT2 happ1 happ2 happ3.
- by move: h1; rewrite /nu_weak_variation_measure=>->.
by move: h2'; rewrite /nu_weak_variation_measure=>->.
Qed.

End NuVariationSubadditive.
