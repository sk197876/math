(** Federer (1969), 4.3.11, p. 448: measurability on each convex
    generator before taking the mass limit of 4.1.24, p. 380.
    The nearest retraction of 4.1.16, pp. 373–374, allows the
    compactness theorem 4.2.17(2), p. 414, on the full source space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  InnerConvex EuclideanCompactNearestMap EuclideanConvexNearestMapLaws
  EuclideanConvexNearestMapOwnNorm
  LipschitzUP LipschitzBasic LipschitzConstantSealed OpenLocalLipschitzCompact
  MetricLocalLipschitzComposition
  CurrentSpaces CurrentSupportGeometry CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzComposition CurrentFlatLipschitzSupportAgreement CurrentFlatLipschitzPushforwardBasic
  FlatCurrentsUP FlatCurrentFinite FlatCurrentUnion
  RectifiableCurrentBasic RectifiableCurrentPushforward IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentMonotone IntegralCurrentGroupSpaces IntegralFlatCurrentMetric
  FlatChainsModNuPushforward FlatCompactnessStatement FlatCompactnessTheorem
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic BorelFunctionUP BorelFunctionBasic
  PartialFunctionBasic MapSliceDefinition SlicePropertiesImageSlice
  SliceIntegralConvexIndex SliceIntegralGaugeMaps SliceIntegralCompactSource.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralConvexImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d N n k : nat.
Local Notation p := (k+n)%N.
Local Notation X j := (R_n R j).
Local Notation NX j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hNX j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation M j := (real_norm_metric_space (hNX j)).
Local Notation Full := (@setT (X d)).
Local Notation hFull := (fun (x : X d) (_ : True) => @norm_full_domain_interior R (X d) (NX d) x).
Variables (Z : set (X d)) (U : set (X N)).
Hypothesis hZ : forall z, Z z -> norm_domain_interior (NX d) Z z.
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Variable J : smooth_compact_set (hNX d) Z.
Variable K : smooth_compact_set (hNX N) U.
Hypotheses (hJ : smooth_compact_carrier J !=set0) (hConvex : is_inner_convex (smooth_compact_carrier J)).
Variable g : X d -> X N.
Hypothesis hImage : forall z, Z z -> U (g z).
Hypothesis hg : @is_locally_metric_lipschitz R (M d) (M N) Z g.
Hypothesis hJK : forall z, smooth_compact_carrier J z -> smooth_compact_carrier K (g z).
Variable f : X N -> X n.
Hypothesis hf : @is_locally_metric_lipschitz R (M N) (M n) U f.
Variable S : @current_space R h2 d Z hZ p.
Hypothesis hSI : @is_integral_current_supported_in R h2 d Z hZ p J S.
Let hSK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hSI).
Let hS : @is_flat_current R h2 d p Z hZ S := ex_intro _ J hSK.
Let W := @CurrentFlatLipschitzPushforward.value R h2 d N p Z U hZ hU g hImage hg S hS.
Let hW := (@CurrentFlatLipschitzPushforward.laws R h2 d N p Z U hZ hU g hImage hg S hS).1.
Local Notation Slice := (@map_slice R h2 N n k U hU f hf W hW).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_integral_convex_image_measurable]: apply the
    image identity of 4.3.2(7), p. 438, and the continuous image map
    from 4.1.14, p. 371, on each compact sublevel. *)
Theorem slice_integral_convex_image_measurable :
  exists u : M n -> G, exists C : nat -> set G,
    (forall j, compact (C j)) /\ is_measure_measurable_function Leb (partial_function_total u) /\
    measure_almost_everywhere Leb [set y | inc (u y) = Slice y /\ exists j, C j (u y)].
Proof.
pose A := smooth_compact_carrier J.
pose P := @euclidean_compact_convex_nearest_map R d A (smooth_compact_is_compact J) hJ hConvex.
have hP := @euclidean_compact_convex_nearest_map_laws R d A (smooth_compact_is_compact J) hJ hConvex.
have hp := @euclidean_convex_nearest_map_own_norm_lipschitz R d A P hP hConvex Full.
have hpZ x : Z (P x) := smooth_compact_in_domain J (P x)
  (@euclidean_convex_nearest_map_range R d A P hP x).
pose g' x := g (P x).
pose hG' x (_ : Full x) := @hImage (P x) (hpZ x).
pose hg' := @metric_local_lipschitz_composition R (M d) (M d) (M N) Full Z P g
  (fun x _ => hpZ x) (metric_lipschitz_is_local hp) hg.
pose f' x := f (g' x).
pose hf' := @metric_local_lipschitz_composition R (M d) (M N) (M n) Full U g' f hG' hg' hf.
pose idZ := fun x : X d => x.
pose hIdZ x (_ : Z x) := (Logic.I : Full (idZ x)).
have hIdLip : @is_metric_lipschitz_bound R (M d) (M d) Z idZ 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite /idZ mul1r.
pose hi := metric_lipschitz_is_local (metric_lipschitz_of_bound hIdLip).
pose JF := @current_compact_index_in_open R d Z Full J (subsetT (smooth_compact_carrier J)).
have hRet := @slice_integral_convex_index_retract R d Full JF hJ hConvex.
pose SF := @CurrentFlatLipschitzPushforward.value R h2 d d p Z Full hZ hFull idZ hIdZ hi S hS.
pose Jid := @current_lipschitz_compact_image R d d Z Full hZ idZ hIdZ hi J.
have hJF : smooth_compact_carrier Jid `<=` smooth_compact_carrier JF.
  by rewrite /Jid current_lipschitz_compact_image_carrier; move=> _ [z hz <-].
have hSF := @integral_current_compact_monotone R h2 d Full hFull Jid JF hJF p SF
  (@slice_integral_current_push_supported R h2 d d p Full Z hFull hZ J idZ hIdZ hi S hS hSI).
pose hSFK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hSF).
pose hSFflat : @is_flat_current R h2 d p Full hFull SF := ex_intro _ JF hSFK.
pose WF := @CurrentFlatLipschitzPushforward.value R h2 d N p Full U hFull hU g' hG' hg' SF hSFflat.
pose hWF := (@CurrentFlatLipschitzPushforward.laws R h2 d N p Full U hFull hU
  g' hG' hg' SF hSFflat).1.
pose gZ x := g' (idZ x).
pose hGZ x (_ : Z x) := @hG' (idZ x) Logic.I.
pose hgZ := @metric_local_lipschitz_composition R (M d) (M d) (M N) Z Full idZ g' hIdZ hi hg'.
have hAgree x : @current_support R h2 d Z hZ p S x -> gZ x = g x.
  move=> hx; have hxJ := @flat_current_supported_support R h2 d p Z hZ J S hSK x hx.
  by rewrite /gZ /g' /idZ (@euclidean_convex_nearest_map_fixed R d A P hP x hxJ).
have hWF_eq : WF = W.
  have hComp := @current_flat_lipschitz_pushforward_composition R h2 d d N p Z Full U hZ hFull hU
    idZ g' hIdZ hG' hi hg' S hS.
  have hSame := @current_flat_lipschitz_support_agreement R h2 d N p Z U hZ hU
    gZ g hGZ hImage hgZ hg S hS hAgree.
  pose hP0 := (@CurrentFlatLipschitzPushforward.laws R h2 d d p Z Full hZ hFull idZ hIdZ hi S hS).1.
  transitivity (@CurrentFlatLipschitzPushforward.value R h2 d N p Full U hFull hU g' hG' hg' SF hP0).
  - exact: current_flat_lipschitz_pushforward_proof_independent.
  exact: eq_trans (esym hComp) hSame.
have hSliceEq y : @map_slice R h2 N n k U hU f hf WF hWF y = Slice y.
  have hEqual (W0 W1 : @current_space R h2 N U hU p)
      (h0 : @is_flat_current R h2 N p U hU W0) (h1 : @is_flat_current R h2 N p U hU W1) :
      W0=W1 -> @map_slice R h2 N n k U hU f hf W0 h0 y = @map_slice R h2 N n k U hU f hf W1 h1 y.
    move=> e; subst W1; by rewrite (Prop_irrelevance h0 h1).
  exact: (@hEqual WF W hWF hW hWF_eq).
have hLipF := @norm_open_local_lipschitz_compact R (X d) (X n) (NX d) (NX n) (hNX d) (hNX n)
  Full f' (smooth_compact_carrier JF) hFull hf' (smooth_compact_is_compact JF) (smooth_compact_in_domain JF).
have [v [hv hV]] := @slice_integral_source_compact_measurable R h2 d n k JF hRet
  f' hf' _ (LipschitzConstant.laws hLipF) SF hSF.
pose Jg := @current_lipschitz_compact_image R d N Full U hFull g' hG' hg' JF.
have hJg : smooth_compact_carrier Jg `<=` smooth_compact_carrier K.
  rewrite /Jg current_lipschitz_compact_image_carrier=> _ [z hz <-].
  by rewrite /g' (@euclidean_convex_nearest_map_fixed R d A P hP z hz); exact: hJK.
have hLipG := @norm_open_local_lipschitz_compact R (X d) (X N) (NX d) (NX N) (hNX d) (hNX N)
  Full g' (smooth_compact_carrier JF) hFull hg' (smooth_compact_is_compact JF) (smooth_compact_in_domain JF).
pose H := @integral_flat_current_metric R h2 d k Full hFull JF.
pose push := @nu_flat_push_carrier R h2 d N Full U hFull hU g' hG' hg' JF k.
pose embed := @slice_integral_flat_compact_inclusion R h2 N k U hU Jg K hJg.
pose lift (x : H) := embed (push x).
have hPush := @slice_integral_flat_push_continuous R h2 N d k U Full hU hFull JF g' hG' hg'
  _ (LipschitzConstant.laws hLipG).
have hEmbed := @slice_integral_flat_compact_inclusion_continuous R h2 N k U hU Jg K hJg.
have hLift : continuous lift by move=> x; exact: continuous_comp (hPush x) (hEmbed (push x)).
exists (fun y => lift (v y)), (fun j => lift @` @flat_compactness_integral_set R h2 d k JF (j%:R)).
split.
- move=> j; apply: (continuous_compact (continuous_subspaceT hLift)).
  exact: (@federer_4_2_17_2 R h2 d k JF j%:R hRet (ler0n R j)).
split.
- apply: (@measurable_total_borel_postcomposition R (M n) H G Leb hLeb v lift hv).
  exact: continuous_borel_function hLift.
have hNat := @federer_4_3_2_7_slice R h2 d N n k Full hFull U hU g' hG' hg' f hf JF SF hSFK hSFflat hWF.
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hV hNat)).
move=> y [[eV [j hj]] [hY eY]]; split; last by exists j; exists (v y).
rewrite /lift slice_integral_flat_compact_inclusionE /push nu_flat_push_carrierE.
rewrite -hSliceEq -eY.
exact: (@current_flat_lipschitz_pushforward_congruence R h2 d N k Full U hFull hU g' hG' hg' _ _ _ _ eV).
Qed.
End SliceIntegralConvexImage.
