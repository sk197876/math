(** Federer (1969), 4.3.11, p. 449: the original density
    and normalized contraction in the Hausdorff integral
    for one chart weight. The change of measure is signed
    area, 3.2.5, p. 244. The boundary can be deleted by
    2.4.9, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormOpenDomainLaws NormClassZeroTopology ScalarNormExtendedEmbedding
  NormDifferentialChain NormAffineFibreConstant NormFiniteLinearBound HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric EuclideanDistributionMeasureContext
  EuclideanFullDomainMeasure
  FiniteCoordinates EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanLebesgueDimensions
  EuclideanDifferentialOrientationContinuity EuclideanLinearMaps ExteriorGrading ExteriorMaps ExteriorNorm
  FiniteExteriorPowers AlternatingForms AlternatingDual AlternatingPairing CurrentVectorContraction
  CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentIntegrationCriterion CurrentCoefficientNorms
  CurrentOrientationSealed CurrentOpenAmbientVariationSealed CurrentDensityAction
  MetricDensities PartialFunctionUP MapSliceBallForm LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  BorelFunctionUP BorelFunctionBasic BorelFamilyBasic TopologicalBorel
  BorelRegularMeasureUP RealMetricBackground
  HausdorffMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP SummableRealFunctionUP
  SubsetIntegralNullReplacement RealSubsetIntegralGraph SliceTransverseFibreFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation cv a q := (@current_value R h2 a (U a) (hU a) q).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation spt a q := (@current_support R h2 a (U a) (hU a) q).
Local Notation H := (@hausdorff_measure R (IT N) k).
Local Notation hH := (@hausdorff_measure_is_measure R (IT N) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation i := (@euclidean_first_injection_map R n k).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation q := (@euclidean_last_block_map R n k).
Local Notation top := (e_lambda (@coordinate_basis R k) (ord_tuple k)).
Local Notation Omega := (@map_slice_volume_form R h2 n).
Local Notation VN := (@exterior_norm R (euclidean_two_nonzero R) (E N)
  (@euclidean_inner_product R N) (@euclidean_inner_productP R N) k).
Variables (f:E N->E n) (D:E N->Hom (E N) (E n)) (z:E n).
Variables (T:C N m) (hT:@is_integration_representable_current R h2 N m (U N) (hU N) T).
Local Notation Dim := (@metric_density R (XT N) m
  (@CurrentOpenAmbientVariation.value R h2 N m (U N) (hU N) T hT)).
Local Notation Ori := (@CurrentOrientation.value R h2 N m (U N) (hU N) T hT).
Local Notation pt x := (@euclidean_full_domain_point R N x).
Local Notation Fibre := [set x : E N | f x=z /\ spt N m T x].

(** Source for [slice_transverse_fibre_multiplicity]: the actual
    density of the variation in the coefficient of Federer 4.3.11,
    p. 449. *)
Definition slice_transverse_fibre_multiplicity x : R :=
  xget 0 [set c:R | partial_function_graph Dim x c%:E].
(** Source for [slice_transverse_fibre_orientation]: the actual
    oriented unit vector of the source current in Federer 4.3.11,
    p. 449, with the representation from 4.1.7, p. 357. *)
Definition slice_transverse_fibre_orientation x : exterior_power (E N) m :=
  xget 0 [set w | partial_function_graph Ori (pt x) w].
Local Notation Tm := slice_transverse_fibre_multiplicity.
Local Notation To := slice_transverse_fibre_orientation.
Local Notation contract x := (@current_vector_contraction R h2 (E N) n k
  (To x) (A_m_dual (hom_as_linear (D x)) Omega)).
(** Source for [slice_transverse_fibre_vector]: the density times
    the normalized contracted orientation in Federer 4.3.11, p. 449. *)
Definition slice_transverse_fibre_vector x : exterior_power (E N) k :=
  (Tm x)*:((VN (contract x))^-1*:contract x).

Variable a:E N->R.
(** Source for [slice_transverse_fibre_field]: the weighted
    coefficient on the prescribed fibre in Federer 4.3.11, p. 449. *)
Definition slice_transverse_fibre_field x : exterior_power (E N) k :=
  if pselect (Fibre x) then a x*:slice_transverse_fibre_vector x else 0.
Local Notation E0 := (Fibre `&` [set x | a x!=0]).
Variables (Phi:E N->E m) (Psi:E m->E N) (J:E m->Hom (E m) (E N))
  (V B : set (XT m)) (Z: set (IT N)) (theta beta:E m->R).
Hypotheses (hPsi : is_norm_class_one_field (NX m) (NX N) (U m) Psi J)
  (hLip : @is_metric_lipschitz R (IT m) (IT N) (U m) Psi)
  (hInv : forall u v,V u -> V v -> Psi u=Psi v -> u=v)
  (hChart : forall u,V u -> [/\ injective (J u), f (Psi u)=p u &
    hom_comp (D (Psi u)) (J u)=p])
  (hTheta : is_borel_function (fun u:IT m=>(theta u:real_line_metric R)))
  (hBeta : norm_class_zero (NX m) (fun u:R^o=>`|u|) (U m) beta)
  (hZ : H Z=0%E)
  (hFrom : forall x,E0 x -> ~Z x -> [/\ V (Phi x), Psi (Phi x)=x, beta (Phi x)=a x & ~B (Phi x)])
  (hInto : forall u,beta u!=0 -> V u /\ a (Psi u)!=0)
  (hVan : forall u,beta u!=0 -> B u -> theta u=0)
  (hPoint : forall u,beta u!=0 -> ~B u ->
    (spt N m T (Psi u) <-> theta u!=0) /\
    (theta u!=0 -> beta u=a (Psi u) /\
      partial_function_graph Dim (Psi u) (`|theta u|)%:E /\
      partial_function_graph Ori (pt (Psi u))
        ((if theta u<0 then -1 else 1)*:euclidean_differential_orientation (J u)))).
Local Notation join v := (@euclidean_block_join R n k (z,v)).
Local Notation F v := (Psi (join v)).
Local Notation P v := (hom_comp (J (join v)) j).
Local Notation rho v := (theta (join v)*beta (join v)).
Local Notation A := [set v : IT k | theta (join v)!=0 /\ beta (join v)!=0].
Variable S:C N k.
Hypothesis hAction : forall psi : Dt N k, is_measure_integral Leb (real_total_integrand
  (fun v=>rho v*pairing (exterior_power_map (hom_as_linear (P v)) k top) (tv N k psi (F v))))
  (cv N k S psi)%:E.

(** Source for [slice_transverse_fibre_field_action]: the
    weighted chart action has the original fibre coefficient
    of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_fibre_field_action :
  @is_current_density_action R h2 N k H slice_transverse_fibre_field S.
Proof.
have eP v : p (join v)=z := congr1 fst (@euclidean_block_joinK R n k (z,v)).
have eQ v : q (join v)=v := congr1 snd (@euclidean_block_joinK R n k (z,v)).
have eJoin v : join v = i z+j v.
  have h := @euclidean_block_linear_decomposition R n k (join v).
  change (join v = i (p (join v))+j (q (join v))) in h.
  by rewrite eP eQ in h.
have hJb := @norm_finite_linear_bounded R (E k) (E m) (NX k) (NX m) (hNX k) (hNX m)
  k (@coordinate_basis R k) (@coordinate_basisP R k) j.
have [l [hl hL]] := hJb.
have hJoin : @is_metric_lipschitz R (IT k) (IT m) (U k) (fun v=>join v).
  have hl0 : 0<l+1 := ltr_wpDl hl ltr01.
  exists (l+1); split; first exact: hl0.
  split; first exact: ltW hl0.
  move=> u v _ _.
  have e : (i z+j u)-(i z+j v)=j u-j v.
    by rewrite opprD addrA [i z+j u]addrC addrK.
  rewrite !inner_metric_distanceE !eJoin e -(linB (hom_linear j)).
  apply: le_trans (@hL (u-v)) _.
  have hLe : l<=l+1 by rewrite lerDl.
  exact: (ler_wpM2r (real_seminorm_nonnegative (hNX k).1 _) hLe).
have hJoinC := metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hJoin).
have hFLip : @is_metric_lipschitz R (IT k) (IT N) (U k) (fun v=>F v).
  have [M [hM0 hM]] := hLip.
  have [L [hL0 hL1]] := hJoin.
  exists (M*L); split; first exact: mulr_gt0 hM0 hL0.
  split; first exact: mulr_ge0 hM.1 hL1.1.
  move=> u v _ _.
  have h := le_trans (hM.2 (join u) (join v) Logic.I Logic.I)
    (ler_wpM2l hM.1 (hL1.2 u v Logic.I Logic.I)).
  by rewrite -mulrA.
have hBNonzero : @borel_set (real_line_metric R) [set x | x!=0].
  have e : [set x:real_line_metric R | x!=0]=(~` [set (0:real_line_metric R)]).
    by apply/seteqP; split=> x; [move=> /eqP|move=> hx; apply/eqP].
  rewrite e; apply: open_borel_set; apply: closed_openC.
  apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
have hBetaC : continuous (fun u : IT m=>(beta u:real_line_metric R)).
  move=> u; exact: (continuous_comp (@euclidean_distribution_inner_to_norm R m u)
    (continuous_comp (@norm_class_zero_continuous_at R (E m) R^o (NX m) (fun v:R^o=>`|v|)
      (hNX m) (@scalar_absolute_value_norm R) (U m) beta u hBeta Logic.I)
      (@ScalarNormExtendedEmbedding.scalar_norm_real_identity_continuous R (beta u)))).
have hLook : measure_measurable Leb A.
  apply: (@borel_regular_borel_measurable R (IT k) Leb (@euclidean_lebesgue_is_measure R k)
    (@euclidean_lebesgue_borel_regular R k)).
  apply: (@borel_family_binary_intersection (IT k) setT _ (borel_sets_family (IT k))).
  - exact: (borel_function_preimage
      (borel_function_composition (continuous_borel_function hJoinC) hTheta) hBNonzero).
  exact: (borel_function_preimage
    (borel_function_composition (continuous_borel_function hJoinC) (continuous_borel_function hBetaC)) hBNonzero).
have hFInj v w : A v -> A w -> F v=F w -> v=w.
  move=> hv hw e; have h := @hInv _ _ (@hInto _ hv.2).1 (@hInto _ hw.2).1 e.
  by move: (congr1 q h); rewrite !eQ.
have hDiff v : A v -> has_norm_differential (NX k) (NX N) (U k) (fun w=>F w) v (P v).
  move=> _.
  have hJ : has_norm_differential (NX k) (NX m) (U k) (fun w=>join w) v j.
    have e : (fun w:E k=>join w)=(fun w=>i z+j w) := funext eJoin.
    rewrite e; exact: (@norm_differential_affine_left R (E k) (E m) (NX k) (NX m) (hNX k) (hNX m)
      (U k) j (i z) v (hU k v Logic.I) hJb).
  have h := @norm_differential_chain R (E k) (E m) (E N) (NX k) (NX m) (NX N) (hNX k) (hNX m) (hNX N)
    (U k) (U m) (fun w=>join w) Psi v j (J (join v)) hJ (norm_class_one_differential hPsi Logic.I).
  have e : (fun w:E k=>U k w /\ U m (join w))=U k by apply/seteqP; split=> // w _; split.
  by rewrite e in h.
have hOff v : ~A v -> rho v=0.
  move=> h.
  case: (eqP : reflect (theta (join v)=0) (theta (join v)==0))=> ht; first by rewrite ht mul0r.
  case: (eqP : reflect (beta (join v)=0) (beta (join v)==0))=> hb; first by rewrite hb mulr0.
  by exfalso; apply: h; split; apply/eqP.
pose s (v : IT k) : R := if theta (join v)<0 then -1 else 1.
pose b (x : IT N) : R := a x*Tm x.
have hAChart v : A v -> injective (J (join v)) /\ hom_comp (D (F v)) (J (join v))=p /\
    spt N m T (F v) /\ beta (join v)=a (F v) /\ Tm (F v)=`|theta (join v)| /\
    To (F v)=s v*:euclidean_differential_orientation (J (join v)).
  move=> [ht hb].
  have [hJ0 _ hDJ] := @hChart _ (@hInto _ hb).1.
  have hu : ~B (join v) by move=> h; move: ht; rewrite (@hVan _ hb h) eqxx.
  have [hS hP] := @hPoint _ hb hu.
  have [hBe [hD0 hO0]] := hP ht.
  have hM := @xgetPex R 0 [set c:R | partial_function_graph Dim (F v) c%:E]
    (ex_intro (fun c:R=>partial_function_graph Dim (F v) c%:E) `|theta (join v)| hD0).
  have hT0 := @xgetPex _ 0 [set w | partial_function_graph Ori (pt (F v)) w]
    (ex_intro _ (s v*:euclidean_differential_orientation (J (join v))) hO0).
  have eM : Tm (F v)=`|theta (join v)|.
    exact: (EFin_inj (@partial_function_single_valued _ _ Dim (F v) _ _ hM hD0)).
  have eO : To (F v)=s v*:euclidean_differential_orientation (J (join v)).
    exact: (@partial_function_single_valued _ _ Ori (pt (F v)) _ _ hT0 hO0).
  by split=> //; split=> //; split; [exact: hS.2 ht|split=> //; split].
have hSign v : A v -> `|s v|= 1.
  by move=> _; rewrite /s; case: ifP=> _; rewrite ?normrN normr1.
have hValue v : A v -> rho v=s v*b (F v).
  move=> hv; have [_ [_ [_ [eB [eT _]]]]] := @hAChart v hv.
  rewrite /b eT eB /s; case eNeg : (theta (join v)<0).
  - have hNeg : theta (join v)<0 by rewrite eNeg.
    by rewrite (ltr0_norm hNeg) mulN1r mulrN opprK mulrC.
  have hNonnegative : 0<=theta (join v) by rewrite leNgt eNeg.
  by rewrite (ger0_norm hNonnegative) mul1r mulrC.
have hEqE x : ~Z x -> ((fun v=>F v) @` A) x <-> E0 x.
  move=> hxZ; split.
  - move=> [v hv <-].
    have hV0 := (@hInto _ hv.2).
    have [_ hMap _] := @hChart _ hV0.1.
    have [_ [_ [hS0 _]]] := @hAChart v hv.
    have hLevel : f (F v)=z by rewrite hMap eP.
    exact: (conj (conj hLevel hS0) hV0.2).
  move=> hx.
  have [hxV hxInv eB hxB] := @hFrom x hx hxZ.
  pose v := q (Phi x).
  have e : join v=Phi x.
    have [_ hMap _] := @hChart (Phi x) hxV.
    have he0 : p (Phi x)=z by rewrite -hMap hxInv; exact: hx.1.1.
    rewrite /v -he0; exact: (@euclidean_block_splitK R n k (Phi x)).
  have hb : beta (Phi x)!=0 by rewrite eB; exact: hx.2.
  have hθ : theta (Phi x)!=0.
    by have h := (@hPoint (Phi x) hb hxB).1.1; rewrite hxInv in h; exact: h hx.1.2.
  exists v.
  - change (theta (join v)!=0 /\ beta (join v)!=0).
    by rewrite e; split.
  by rewrite e.
move=> psi.
pose g x := pairing ((b x)*:((VN (contract x))^-1*:contract x)) (tv N k psi x).
have hI0 := @slice_transverse_fibre_formula R h2 n k N A (fun v:IT k=>F v) (fun v=>J (join v)) D
  hLook hFLip hFInj hDiff (fun v hv=>(@hAChart v hv).1)
  (fun v hv=>(@hAChart v hv).2.1) (fun v=>rho v) s b To hOff hSign
  (fun v hv=>(@hAChart v hv).2.2.2.2.2) hValue
  (tv N k psi) (cv N k S psi)%:E (hAction psi).
have hI1 := @subset_integral_null_replacement R (IT N) H (real_total_integrand g)
  ((fun v:IT k=>F v) @` A) E0 Z (cv N k S psi)%:E hH hZ hEqE hI0.
apply: (@real_subset_integral_total R (IT N) H E0 g
  (fun x=>pairing (slice_transverse_fibre_field x) (tv N k psi x)) (cv N k S psi)%:E _ _).1 hI1.
- move=> x hx; rewrite /slice_transverse_fibre_field; case: pselect=> hx0; last exact: False_rect _ (hx0 hx.1).
  by rewrite /g /b /slice_transverse_fibre_vector scalerA.
move=> x hx; rewrite /slice_transverse_fibre_field; case: pselect=> hx0.
- have ea : a x=0.
    case: (eqP : reflect (a x=0) (a x==0))=> he //.
    exfalso; apply: hx; split; first exact: hx0.
    by apply/eqP.
  by rewrite ea scale0r (bil0l (@pairing_bilinear R (E N) R^o k)).
by rewrite (bil0l (@pairing_bilinear R (E N) R^o k)).
Qed.
End FibreField.
