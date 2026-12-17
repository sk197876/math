(** Federer (1969), 4.1.8, pp. 360–362, and 4.1.14,
    pp. 370–371. The original Cartesian product commutes
    with the original Lipschitz images when its compact
    flat membership is given. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBoundedCartesianProduct
  EuclideanCartesianMap LipschitzUP LipschitzBasic SmoothCompactSet
  CurrentSpaces CurrentCompactPushforwardAlgebra CurrentPushforwardDataIndependence
  CurrentWeakSequenceLimit CurrentAmbientCartesianProduct CurrentAmbientProductPushforward
  CurrentAmbientProductWeakLimit CurrentCartesianMapClass CurrentCartesianMapPullback CurrentCartesianCompact
  CurrentCartesianCompactProjections
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzCompactImage
  FlatCurrentsUP CurrentFlatCompactMonotone CurrentSmoothApproximationUP CurrentLipschitzImageOriginalApproximation
  AdmissibleDeformationTimeProductSmoothing SmoothLipschitzDifferentialRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentAmbientProductLipschitzImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i p := (@current_space R h2 i (U i) (hU i) p).
Local Notation K i := (smooth_compact_set (hN i) (U i)).
Local Notation carrier := smooth_compact_carrier.
Local Notation Flat i p := (@is_flat_current R h2 i p (U i) (hU i)).
Local Notation FlatAt i p A := (@is_flat_current_supported_in R h2 i p (U i) (hU i) A).
Local Notation range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Lip i j := (@is_metric_lipschitz R (M i) (M j) (U i)).
Local Notation LLip i j := (@is_locally_metric_lipschitz R (M i) (M j) (U i)).
Local Notation locally i j f hf := (@metric_lipschitz_is_local R (M i) (M j) (U i) f hf).
Local Notation Image i j p f hf S hS := (@CurrentFlatLipschitzPushforward.value R h2 i j p
  (U i) (U j) (hU i) (hU j) f (range i) hf S hS).
Local Notation ImageLaws i j p f hf S hS := (@CurrentFlatLipschitzPushforward.laws R h2 i j p
  (U i) (U j) (hU i) (hU j) f (range i) hf S hS).
Local Notation SmoothImage i j p f hf S hS := (@current_compact_map_pushforward R h2 i j
  (U i) (U j) (hU i) (hU j) f (range i) hf p S hS).
Local Notation Prod i j p q := (@current_ambient_cartesian_product R h2 i j p q).
Local Notation Map i j k l := (@euclidean_cartesian_map R i j k l).
Local Notation Class i j := (norm_class_all_orders (hN i) (hN j) (U i)).
Local Notation Approx i j A := (@is_current_smooth_approximation R i j (U i) (U j) A).
Local Notation RestrictLip i j A := (@is_metric_lipschitz_bound R (M i) (M j) A).

Local Lemma ambient_global_smooth_data i j (A : K i) (f : X i -> X j) L :
  RestrictLip i j (U i) f L ->
  exists F : nat -> X i -> X j,
    Approx i j A f F /\
    (forall p x y, N j (F p x-F p y) <= L * N i (x-y)).
Proof.
move=> hL.
have hOnA := @metric_lipschitz_bound_restrict R (M i) (M j)
  (U i) (carrier A) f L (fun _ _ => Logic.I) hL.
have [Z [F hF]] := @current_global_smooth_approximation_exists R i j (U i) (U j)
  (hU i) (hU j) A f L hOnA (fun _ _ => Logic.I).
exists F; split; last exact: global_smooth_lipschitz hF.
constructor.
- by move=> p x _.
- exact: global_smooth_class hF.
- exists L; split; first exact hL.1.
  move=> p x hx.
  exact: (@smooth_global_lipschitz_differential_restriction R i j (F p) L (U i)
    hL.1 (global_smooth_class hF p) (global_smooth_lipschitz hF p) (hU i) x Logic.I).
exact: global_smooth_uniform hF.
Qed.

Local Lemma ambient_cartesian_map_difference i j k l (f a : X i -> X k)
    (g b : X j -> X l) z w :
  N (k+l)%N (Map i j k l f g z-Map i j k l a b w) <=
    N k (f (euclidean_block_split z).1-a (euclidean_block_split w).1) +
    N l (g (euclidean_block_split z).2-b (euclidean_block_split w).2).
Proof.
pose p := @euclidean_first_block_map R k l.
pose q := @euclidean_last_block_map R k l.
pose x := Map i j k l f g z.
pose y := Map i j k l a b w.
have h := @euclidean_block_norm_triangle R k l (x-y).
change (is_true (N (k+l)%N (x-y) <= N k (p (x-y))+N l (q (x-y)))) in h.
rewrite (linB (hom_linear p)) (linB (hom_linear q)) in h.
change (is_true (N (k+l)%N (x-y) <= N k ((euclidean_block_split x).1-(euclidean_block_split y).1) +
  N l ((euclidean_block_split x).2-(euclidean_block_split y).2))) in h.
by rewrite /x /y !euclidean_cartesian_map_coordinates in h.
Qed.

(** Source for [current_ambient_product_lipschitz_image]:
    apply the smooth Cartesian law of 4.1.8, pp. 360–362,
    along the simultaneous smooth approximations of 4.1.14,
    p. 370. The two actual factor and product images have
    the prescribed weak limits. *)
Theorem current_ambient_product_lipschitz_image i j k l p q
    (f : X i -> X k) (g : X j -> X l) (hf : Lip i k f) (hg : Lip j l g)
    (hLocal : LLip (i+j)%N (k+l)%N (Map i j k l f g))
    (A : K i) (B : K j) (AB : K (i+j)%N)
    (hAB : carrier AB = @euclidean_cartesian_set R i j (carrier A) (carrier B))
    (S : C i p) (T : C j q) (hS : Flat i p S) (hT : Flat j q T)
    (hP : Flat (i+j)%N (p+q)%N (Prod i j p q S T)) :
  FlatAt i p A S -> FlatAt j q B T -> FlatAt (i+j)%N (p+q)%N AB (Prod i j p q S T) ->
  Image (i+j)%N (k+l)%N (p+q)%N (Map i j k l f g) hLocal (Prod i j p q S T) hP =
    Prod k l p q (Image i k p f (locally i k f hf) S hS) (Image j l q g (locally j l g hg) T hT).
Proof.
move=> hAS hBT hABP.
have [L [hL hLF]] := hf; have [M0 [hM0 hMG]] := hg.
have [F [hF hFL]] := @ambient_global_smooth_data i k A f L hLF.
have [G [hG hGL]] := @ambient_global_smooth_data j l B g M0 hMG.
pose H a := Map i j k l (F a) (G a).
pose hClass a : Class (i+j)%N (k+l)%N (H a) :=
  @current_cartesian_map_smooth R i j k l (F a) (G a)
    (current_smooth_approximation_class hF a) (current_smooth_approximation_class hG a).
have hApprox : Approx (i+j)%N (k+l)%N AB (Map i j k l f g) H.
  constructor; first by move=> a x _.
  - exact hClass.
  - have hLM := addr_ge0 (ltW hL) (ltW hM0).
    have hLeL : L<=L+M0 by rewrite lerDl (ltW hM0).
    have hLeM : M0<=L+M0 by rewrite lerDr (ltW hL).
    exists (L+M0); split; first exact hLM.
    move=> a x hx.
    apply: (@smooth_global_lipschitz_differential_restriction R (i+j)%N (k+l)%N
      (H a) (L+M0) (U (i+j)%N) hLM (hClass a) _ (hU (i+j)%N) x Logic.I)=> z w.
    have hF0 : @is_metric_lipschitz_bound R
        (inner_metric_space (@euclidean_inner_productP R i))
        (inner_metric_space (@euclidean_inner_productP R k)) (U i) (F a) (L+M0).
      split; first exact hLM.
      move=> x0 y0 _ _; rewrite !inner_metric_normE.
      exact: le_trans (hFL a y0 x0) (ler_wpM2r (inner_norm_nonnegative _ _) hLeL).
    have hG0 : @is_metric_lipschitz_bound R
        (inner_metric_space (@euclidean_inner_productP R j))
        (inner_metric_space (@euclidean_inner_productP R l)) (U j) (G a) (L+M0).
      split; first exact hLM.
      move=> x0 y0 _ _; rewrite !inner_metric_normE.
      exact: le_trans (hGL a y0 x0) (ler_wpM2r (inner_norm_nonnegative _ _) hLeM).
    have h := @euclidean_cartesian_map_lipschitz_bound R i j k l (F a) (G a)
      (U i) (U j) (L+M0) hF0 hG0.
    have hZW := h.2 w z (conj Logic.I Logic.I) (conj Logic.I Logic.I).
    by rewrite !inner_metric_normE in hZW.
  move=> e he.
  have he2 : 0<e/2 by rewrite divr_gt0 // ltr0n.
  have [a ha] := current_smooth_approximation_uniform hF he2.
  have [b hb] := current_smooth_approximation_uniform hG he2.
  exists (maxn a b)=> c hc z hz.
  have hz' : carrier AB z := hz.
  rewrite hAB in hz'.
  have [hzA hzB] := hz'.
  apply: le_lt_trans (@ambient_cartesian_map_difference i j k l (F c) f (G c) g z z) _.
  have hSum := ltrD (ha c (leq_trans (leq_maxl a b) hc) _ hzA)
    (hb c (leq_trans (leq_maxr a b) hc) _ hzB).
  by rewrite -mulrDr -mulr2n -(mulr_natr ((2:R)^-1) 2) mulVf ?pnatr_eq0 // mulr1 in hSum.
pose P := Prod i j p q S T.
pose S' := Image i k p f (locally i k f hf) S hS.
pose T' := Image j l q g (locally j l g hg) T hT.
pose P' := Image (i+j)%N (k+l)%N (p+q)%N (Map i j k l f g) hLocal P hP.
pose hCS := @flat_supported_current_compact R h2 i p (U i) (hU i) A S hAS.
pose hCT := @flat_supported_current_compact R h2 j q (U j) (hU j) B T hBT.
pose hCP := @flat_supported_current_compact R h2 (i+j)%N (p+q)%N (U (i+j)%N) (hU (i+j)%N) AB P hABP.
have hFP := @current_lipschitz_image_original_approximation_weak R h2 i k p (U i) (U k)
  (hU i) (hU k) f (range i) (locally i k f hf) A S hAS S'
  ((ImageLaws i k p f (locally i k f hf) S hS).2 A hAS) F hF.
have hGP := @current_lipschitz_image_original_approximation_weak R h2 j l q (U j) (U l)
  (hU j) (hU l) g (range j) (locally j l g hg) B T hBT T'
  ((ImageLaws j l q g (locally j l g hg) T hT).2 B hBT) G hG.
have hHP := @current_lipschitz_image_original_approximation_weak R h2 (i+j)%N (k+l)%N (p+q)%N
  (U (i+j)%N) (U (k+l)%N) (hU (i+j)%N) (hU (k+l)%N) (Map i j k l f g) (range (i+j)%N)
  hLocal AB P hABP P'
  ((ImageLaws (i+j)%N (k+l)%N (p+q)%N (Map i j k l f g) hLocal P hP).2 AB hABP) H hApprox.
pose Si a := SmoothImage i k p (F a) (current_smooth_approximation_class hF a) S hCS.
pose Ti a := SmoothImage j l q (G a) (current_smooth_approximation_class hG a) T hCT.
pose Pi a := SmoothImage (i+j)%N (k+l)%N (p+q)%N (H a)
    (current_smooth_approximation_class hApprox a) P hCP.
have eFSeq a : @current_compact_map_pushforward R h2 i k (U i) (U k) (hU i) (hU k)
    (F a) (current_smooth_approximation_image hF a) (current_smooth_approximation_class hF a) p S hCS = Si a.
  by rewrite /Si (Prop_irrelevance (current_smooth_approximation_image hF a) (range i)).
have eGSeq a : @current_compact_map_pushforward R h2 j l (U j) (U l) (hU j) (hU l)
    (G a) (current_smooth_approximation_image hG a) (current_smooth_approximation_class hG a) q T hCT = Ti a.
  by rewrite /Ti (Prop_irrelevance (current_smooth_approximation_image hG a) (range j)).
have eHSeq a : @current_compact_map_pushforward R h2 (i+j)%N (k+l)%N
    (U (i+j)%N) (U (k+l)%N) (hU (i+j)%N) (hU (k+l)%N) (H a)
    (current_smooth_approximation_image hApprox a) (current_smooth_approximation_class hApprox a)
    (p+q)%N P hCP = Pi a.
  by rewrite /Pi (Prop_irrelevance (current_smooth_approximation_image hApprox a) (range (i+j)%N)).
have eq a : Pi a = Prod k l p q (Si a) (Ti a).
  have e := @current_ambient_product_pushforward R h2 i j k l (F a) (G a)
    (current_smooth_approximation_class hF a) (current_smooth_approximation_class hG a)
    p q S T hCS hCT.
  rewrite /Pi (Prop_irrelevance (current_smooth_approximation_class hApprox a) (hClass a))
    (Prop_irrelevance hCP (@current_ambient_cartesian_product_compact R h2 i j p q S T hCS hCT)).
  have eF := Prop_irrelevance
    (@current_cartesian_factor_open_class R i k (U i) (hU i) (F a)
      (current_smooth_approximation_class hF a)) (current_smooth_approximation_class hF a).
  have eG := Prop_irrelevance
    (@current_cartesian_factor_open_class R j l (U j) (hU j) (G a)
      (current_smooth_approximation_class hG a)) (current_smooth_approximation_class hG a).
  by rewrite eF eG in e.
rewrite (funext eFSeq) in hFP.
rewrite (funext eGSeq) in hGP.
rewrite (funext eHSeq) (funext eq) in hHP.
exact: (@current_ambient_product_weak_identification R h2 k l p q (U (k+l)%N)
  (@current_cartesian_full_domain R k l) (hU (k+l)%N) Si Ti S' T' P' hFP hGP hHP).
Qed.

(** Source for [current_ambient_product_flat_lipschitz_image]:
    the compact bounds in Federer 4.1.8, p. 360, and the
    original flat union of 4.1.12, p. 368, yield a common
    rectangle for all three flat witnesses. *)
Theorem current_ambient_product_flat_lipschitz_image i j k l p q
    (f : X i -> X k) (g : X j -> X l) (hf : Lip i k f) (hg : Lip j l g)
    (hLocal : LLip (i+j)%N (k+l)%N (Map i j k l f g))
    (S : C i p) (T : C j q) (hS : Flat i p S) (hT : Flat j q T)
    (hP : Flat (i+j)%N (p+q)%N (Prod i j p q S T)) :
  Image (i+j)%N (k+l)%N (p+q)%N (Map i j k l f g) hLocal (Prod i j p q S T) hP =
    Prod k l p q (Image i k p f (locally i k f hf) S hS) (Image j l q g (locally j l g hg) T hT).
Proof.
have [A0 hA0] := hS; have [B0 hB0] := hT; have [P0 hP0] := hP.
pose P1 := @Build_smooth_compact_set R (X (i+j)%N) (N (i+j)%N) (hN (i+j)%N)
  (@euclidean_cartesian_set R i j (U i) (U j)) (carrier P0)
  (fun _ _ => conj Logic.I Logic.I) (smooth_compact_is_compact P0).
have [A1 [B1 [eA1 eB1]]] := @current_cartesian_compact_projections R i j (U i) (U j)
  (hU i) (hU j) P1.
pose A := smooth_compact_union A0 A1.
pose B := smooth_compact_union B0 B1.
pose AB := @Build_smooth_compact_set R (X (i+j)%N) (N (i+j)%N) (hN (i+j)%N) (U (i+j)%N)
  (@euclidean_cartesian_set R i j (carrier A) (carrier B)) (fun _ _ => Logic.I)
  (@current_cartesian_compact R i j (carrier A) (carrier B)
    (smooth_compact_is_compact A) (smooth_compact_is_compact B)).
have hPA : carrier P0 `<=` carrier AB.
  move=> z hz; split; right.
  - rewrite eA1; by exists z.
  rewrite eB1; by exists z.
exact: (@current_ambient_product_lipschitz_image i j k l p q f g hf hg hLocal A B AB (erefl _)
  S T hS hT hP
  (@flat_current_compact_monotone R h2 i p (U i) (hU i) A0 A (fun x hx=>or_introl hx) S hA0)
  (@flat_current_compact_monotone R h2 j q (U j) (hU j) B0 B (fun x hx=>or_introl hx) T hB0)
  (@flat_current_compact_monotone R h2 (i+j)%N (p+q)%N (U (i+j)%N) (hU (i+j)%N) P0 AB hPA
    (Prod i j p q S T) hP0)).
Qed.
End CurrentAmbientProductLipschitzImage.
