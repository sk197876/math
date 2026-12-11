(** Federer (1969), 4.2.26, pp. 427-428: "||T_1 + T_2||^nu <=
    ||T_1||^nu + ||T_2||^nu" for Lipschitzian u.  For approximating
    sequences R1_i, R2_i, R3_i of T_1, T_2, T_1 + T_2 and a Lipschitzian
    u with 0 < a < u < b on the compact sets, the limits of int u
    d||Rj_i|| (p. 427: b M^nu(T_j) - int_a^b M^nu(Sj_r) dL^1 r) satisfy
    l_3 <= l_1 + l_2 ([nu_variation_profile_subadditive]).  For L^1
    almost all r, M^nu(T_j) - M^nu(Sj_r) = M^nu(T_j - Sj_r)
    ([nu_sublevel_complement_mass]) and S3_r = S1_r + S2_r modulo nu
    ([nu_sublevel_limit_sum_ae]), hence the integrands are subadditive;
    the term a M^nu(T_j) is subadditive because a > 0. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity SmoothCompactSet
  IsotropyGroupTopology CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentSlicesUP
  NormalCurrentsUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuInterior FlatChainsModNuMass
  FlatChainsModNuSublevelLimit FlatChainsModNuBoundaryApprox
  FlatChainsModNuVariationLayer FlatChainsModNuVariationLimit
  FlatChainsModNuRealLimits FlatChainsModNuSublevelComplement
  FlatChainsModNuSublevelSum.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  MeasureIntegralComparison MeasureRestriction CumulativeIntegrationByParts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Notation lim_eps x l:=(forall e,0<e->exists N:nat,forall i,(N<=i)%N->
  `|x i-l|<e).

(** Source for [nu_zmod_cong]: Federer 4.2.26, p. 428, "||T_1 +
    T_2||^nu <= ||T_1||^nu + ||T_2||^nu"; supporting identity: (t1 + t2 -
    s3) - ((t1 - s1) + (t2 - s2)) = s1 + s2 - s3. *)
Lemma nu_zmod_cong (V:zmodType) (t1 t2 s1 s2 s3:V):
  (t1+t2-s3)-((t1-s1)+(t2-s2))=s1+s2-s3.
Proof.
rewrite (addrACA t1 (-s1) t2 (-s2)) -(opprD s1 s2)
  (opprB (t1+t2) (s1+s2)) (addrC (t1+t2-s3)).
by rewrite -(addrA (s1+s2) (-(t1+t2))) (addKr (t1+t2) (-s3)).
Qed.

Section NuVariationProfileSum.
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
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation mu Y hY:=(@NormalisedCurrent.measure R h2 n _ U hU Y hY).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K1 K2 K3 CC:Index.
Hypothesis hK1:forall x,smooth_compact_carrier K1 x->
  Int (smooth_compact_carrier CC) x.
Hypothesis hK2:forall x,smooth_compact_carrier K2 x->
  Int (smooth_compact_carrier CC) x.
Hypothesis hK3:forall x,smooth_compact_carrier K3 x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variables T1 T2:C m.
Variables R1 R2 R3:nat->C m.
Variable hr1:forall i,reprC m (R1 i).
Variable hr2:forall i,reprC m (R2 i).
Variable hr3:forall i,reprC m (R3 i).
Hypothesis hT1:GIF m T1.
Hypothesis hT2:GIF m T2.
Hypothesis hTK1:forall x,spt m T1 x->Int (smooth_compact_carrier K1) x.
Hypothesis hTK2:forall x,spt m T2 x->Int (smooth_compact_carrier K2) x.
Hypothesis hTK3:forall x,spt m (T1+T2) x->Int (smooth_compact_carrier K3) x.
Hypothesis hMT1:(Mnu m T1< +oo)%E.
Hypothesis hMT2:(Mnu m T2< +oo)%E.
Hypothesis happ1:nu_approximating_sequence nu K1 T1 R1.
Hypothesis happ2:nu_approximating_sequence nu K2 T2 R2.
Hypothesis happ3:nu_approximating_sequence nu K3 (T1+T2) R3.

(** Source for [nu_approximating_difference_repr]: Federer 4.2.26,
    p. 426, approximating sequences R_i in I_(m,K)(U); supporting lemma:
    R_(i+1) - R_i is representable by integration (4.1.24). *)
Lemma nu_approximating_difference_repr (K:Index) (T:C m) (Rs:nat->C m):
  nu_approximating_sequence nu K T Rs->forall i,reprC m (Rs i.+1-Rs i).
Proof.
move=> happ i.
have hI:IntgIn K m (Rs i.+1-Rs i).
  apply: integral_current_add_supported; first exact: happ.1.
  exact: integral_current_negate_supported (happ.1 i).
exact: (integral_current_normal_supported hI).1.1.1.
Qed.

(** Source for [nu_sum_integral_flat]: Federer 4.2.26, p. 428, "if
    T_j in F_m(U) ... for j = 1, 2"; supporting lemma: T_1 + T_2 in
    F_m(U) with M^nu(T_1 + T_2) <= M^nu(T_1) + M^nu(T_2) < oo. *)
Lemma nu_sum_integral_flat:
  GIF m (T1+T2)/\(Mnu m (T1+T2)<=Mnu m T1+Mnu m T2)%E/\
  (Mnu m (T1+T2)< +oo)%E.
Proof.
have hsub:=@federer_4_2_26_mass_subadditive R h2 n U hU nu m T1 T2 hT1 hT2.
have h1:=federer_4_2_26_interior_integral_flat hT1 hTK1.
have h2':=federer_4_2_26_interior_integral_flat hT2 hTK2.
pose L:=Un K1 K2.
have h1L:IFIn L m T1.
  by apply: (integral_flat_current_compact_monotone _ h1)=> x hx; left.
have h2L:IFIn L m T2.
  by apply: (integral_flat_current_compact_monotone _ h2')=> x hx; right.
split; first by exists L; exact: integral_flat_current_add_supported.
split=>//; apply: le_lt_trans hsub _.
by rewrite lte_add_pinfty.
Qed.

(** Source for [nu_variation_profile_subadditive]: Federer 4.2.26,
    p. 428, "if T_j in F_m(U) with M^nu(T_j) < oo for j = 1, 2, then
    ||T_1 + T_2||^nu <= ||T_1||^nu + ||T_2||^nu", for Lipschitzian u.
    Supporting lemma (proof detail supplied): if 0 < a < u < b on K1,
    K2, K3 and c_j(i) = int u d||Rj_i|| -> l_j, then l_3 <= l_1 + l_2.
    By p. 427, l_j = b M^nu(T_j) - J_j, J_j = int_a^b M^nu(Sj_r) dL^1 r;
    for L^1 almost all r, M^nu(T_j) = M^nu(Sj_r) + M^nu(T_j - Sj_r) and
    T_1 + T_2 - S3_r = (T_1 - S1_r) + (T_2 - S2_r) modulo nu, hence
    J_1 + J_2 <= J_3 + (b - a) d with d = M^nu(T_1) + M^nu(T_2) -
    M^nu(T_1 + T_2) >= 0, and a d >= 0. *)
Lemma nu_variation_profile_subadditive (a b:R) (c1 c2 c3:nat->R)
    (l1 l2 l3:R):
  0<a->a<b->(forall x,smooth_compact_carrier K1 x->a<u x<b)->
  (forall x,smooth_compact_carrier K2 x->a<u x<b)->
  (forall x,smooth_compact_carrier K3 x->a<u x<b)->
  (forall i,is_measure_integral (mu (R1 i) (hr1 i))
    (real_total_integrand (fun x:UT=>u (set_val x))) (c1 i)%:E)->
  (forall i,is_measure_integral (mu (R2 i) (hr2 i))
    (real_total_integrand (fun x:UT=>u (set_val x))) (c2 i)%:E)->
  (forall i,is_measure_integral (mu (R3 i) (hr3 i))
    (real_total_integrand (fun x:UT=>u (set_val x))) (c3 i)%:E)->
  lim_eps c1 l1->lim_eps c2 l2->lim_eps c3 l3->l3<=l1+l2.
Proof.
move=> ha hab hu1 hu2 hu3 hc1 hc2 hc3 hl1 hl2 hl3.
have hL1m:=lebesgue_scalar_is_measure R.
have hab':a<=b by exact: ltW.
have hma:=nu_layer_alpha_measure a b.
have [hT3 [hsub hMT3]]:=nu_sum_integral_flat.
have [J1 [hJ1 [hae1 [hp1 [_ hlim1]]]]]:=federer_4_2_26_variation_limit hLip
  hK1 hr1 (nu_approximating_difference_repr happ1) hT1 hTK1 happ1 hMT1 hu1 hab.
have [J2 [hJ2 [hae2 [hp2 [_ hlim2]]]]]:=federer_4_2_26_variation_limit hLip
  hK2 hr2 (nu_approximating_difference_repr happ2) hT2 hTK2 happ2 hMT2 hu2 hab.
have [J3 [hJ3 [hae3 [hp3 [_ hlim3]]]]]:=federer_4_2_26_variation_limit hLip
  hK3 hr3 (nu_approximating_difference_repr happ3) hT3 hTK3 happ3 hMT3 hu3
  hab.
have el1:=nu_eps_unique hl1 (nu_order_limit_eps (hlim1 c1 hc1)).
have el2:=nu_eps_unique hl2 (nu_order_limit_eps (hlim2 c2 hc2)).
have el3:=nu_eps_unique hl3 (nu_order_limit_eps (hlim3 c3 hc3)).
have hM0 (Y:C m):(0<=Mnu m Y)%E by exact: nu_mass_ge0.
have hMf1:Mnu m T1\is a fin_num by rewrite ge0_fin_numE.
have hMf2:Mnu m T2\is a fin_num by rewrite ge0_fin_numE.
have hMf3:Mnu m (T1+T2)\is a fin_num by rewrite ge0_fin_numE.
pose M1:=fine (Mnu m T1); pose M2:=fine (Mnu m T2).
pose M3:=fine (Mnu m (T1+T2)).
pose d:=M1+M2-M3.
have hd0:0<=d.
  rewrite -(fineK hMf1) -(fineK hMf2) -(fineK hMf3) -EFinD lee_fin in hsub.
  by rewrite /d /M1 /M2 /M3; lra.
pose P1:=nu_variation_profile_limit hLip hr1.
pose P2:=nu_variation_profile_limit hLip hr2.
pose P3:=nu_variation_profile_limit hLip hr3.
pose F1 r:=left_half_open_integrand a b P1 r+left_half_open_integrand a b P2 r.
pose F2 r:=left_half_open_integrand a b P3 r+d.
have hI12:=real_total_integral_add hma hJ1 hJ2.
have hcst:is_measure_integral (nu_layer_alpha a b)
    (real_total_integrand (fun=>d)) (d*(b-a))%:E.
  apply: (measure_integral_graph_equivalent _
    (finite_measure_constant_integral hma d (nu_layer_alpha_total hab')))=>x z.
  by rewrite real_total_integrand_graph; exact: iff_refl.
have hI3d:=real_total_integral_add hma hJ3 hcst.
(* the almost-everywhere good set *)
have q1:=(measure_almost_everywhere_on_implication _ _ _).1 hae1.
have q2:=(measure_almost_everywhere_on_implication _ _ _).1 hae2.
have q3:=(measure_almost_everywhere_on_implication _ _ _).1 hae3.
have qD:=(measure_almost_everywhere_on_implication _ _ _).1
  (nu_sublevel_limit_sum_ae hLip hK1 hK2 hK3 hr1 hr2 hr3 happ1 happ2 happ3
    hab).
have hL1b:measure_almost_everywhere L1 [set r|r!=a].
  have hs:(L1 `[a,a]=0)%E by rewrite lebesgue_scalar_segment // subrr.
  apply/eqP; rewrite eq_le (measure_nonnegative hL1m) andbT -hs.
  apply:(measure_mono hL1m)=>r /negP/negPn/eqP->.
  by rewrite /= in_itv /= lexx.
have:=measure_almost_everywhere_and hL1m q1 (measure_almost_everywhere_and
  hL1m q2 (measure_almost_everywhere_and hL1m q3
  (measure_almost_everywhere_and hL1m qD hL1b))).
set Q:=(_ `&` _)=>hQ.
have hQ0:(L1 (~` Q)=0)%E:=hQ.
have hQa:measure_almost_everywhere (nu_layer_alpha a b) Q.
  apply/eqP; rewrite eq_le (measure_nonnegative hma) andbT -hQ0.
  rewrite /nu_layer_alpha /measure_restrict.
  exact:(measure_mono hL1m (@subIsetr _ _ _)).
have hTC (T:C m) (K:Index):GIF m T->
    (forall x,spt m T x->Int (smooth_compact_carrier K) x)->
    (forall x,smooth_compact_carrier K x->Int (smooth_compact_carrier CC) x)->
    IFIn CC m T.
  move=> hT hTK hKC.
  apply: (integral_flat_current_compact_monotone _
    (federer_4_2_26_interior_integral_flat hT hTK)).
  by move=> x hx; exact: (norm_domain_interior_member hNX (hKC _ hx)).
have hle:((J1+J2)%:E<=(J3+d*(b-a))%:E)%E.
  apply: (measure_integral_monotone hma hI12 hI3d).
  apply: (measure_almost_everywhere_mono hma _ hQa)=> r
    [h1 [h2' [h3 [hD hra]]]].
  exists (F1 r)%:E, (F2 r)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin /F1 /F2 /left_half_open_integrand.
  case: ifP=> hr; last by rewrite addr0 add0r.
  have hrab:`]a,b[ r.
    by move/andP:hr=>[har hrb]; rewrite /= in_itv /= hrb andbT lt_def hra har.
  have [S1 [hS1 hS1c]]:=h1 hrab.
  have [S2 [hS2 hS2c]]:=h2' hrab.
  have [S3 [hS3 hS3c]]:=h3 hrab.
  have e1:=hp1 r S1 hS1 hS1c; have e2:=hp2 r S2 hS2 hS2c.
  have e3:=hp3 r S3 hS3 hS3c.
  have [_ [_ [hF1 [hM1 _]]]]:=happ1.
  have [_ [_ [hF2 [hM2 _]]]]:=happ2.
  have [_ [_ [hF3 [hM3 _]]]]:=happ3.
  have [k1 [hf1 _]]:=nu_sublevel_complement_mass hK1 happ1.1 hT1 hTK1 hMT1
    hF1 hM1 hS1 hS1c.
  have [k2 [hf2 _]]:=nu_sublevel_complement_mass hK2 happ2.1 hT2 hTK2 hMT2
    hF2 hM2 hS2 hS2c.
  have [k3 [hf3 _]]:=nu_sublevel_complement_mass hK3 happ3.1 hT3 hTK3 hMT3
    hF3 hM3 hS3 hS3c.
  have hcong:Mnu m (T1+T2-S3)=Mnu m ((T1-S1)+(T2-S2)).
    apply: federer_4_2_26_mass_congruence; exists CC.
    by rewrite nu_zmod_cong; exact: hD.
  have hG1:GIF m (T1-S1).
    by exists CC; exact: integral_flat_current_subtract_supported
      (hTC _ _ hT1 hTK1 hK1) hS1.
  have hG2:GIF m (T2-S2).
    by exists CC; exact: integral_flat_current_subtract_supported
      (hTC _ _ hT2 hTK2 hK2) hS2.
  have hs:=@federer_4_2_26_mass_subadditive R h2 n U hU nu m _ _ hG1 hG2.
  rewrite -hcong in hs.
  have hTf1:Mnu m (T1-S1)\is a fin_num by rewrite ge0_fin_numE.
  have hTf2:Mnu m (T2-S2)\is a fin_num by rewrite ge0_fin_numE.
  have hTf3:Mnu m (T1+T2-S3)\is a fin_num by rewrite ge0_fin_numE.
  rewrite -(fineK hTf1) -(fineK hTf2) -(fineK hTf3) -EFinD lee_fin in hs.
  rewrite -e1 -(fineK hTf1) -EFinD in k1.
  rewrite -e2 -(fineK hTf2) -EFinD in k2.
  rewrite -e3 -(fineK hTf3) -EFinD in k3.
  have k1':M1 = P1 r+fine (Mnu m (T1-S1)) by rewrite /M1 k1.
  have k2':M2 = P2 r+fine (Mnu m (T2-S2)) by rewrite /M2 k2.
  have k3':M3 = P3 r+fine (Mnu m (T1+T2-S3)) by rewrite /M3 k3.
  by rewrite /d; lra.
rewrite lee_fin in hle.
rewrite el1 el2 el3 -/M1 -/M2 -/M3.
have hda:0<=d*a by apply: mulr_ge0=>//; exact: ltW.
have e:d*(b-a)=d*b-d*a by rewrite mulrBr.
have e2:d*b=b*M1+b*M2-b*M3 by rewrite /d mulrC mulrBr mulrDr.
lra.
Qed.

End NuVariationProfileSum.
