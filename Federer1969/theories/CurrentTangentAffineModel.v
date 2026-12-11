(** Federer (1969), 4.3.16–17, pp. 456–458. The actual affine
    plane model is a proper image of the whole Euclidean fundamental
    current, and its centred rescalings are the same linear model. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormClassOneUP NormClassZeroTopology NormRegularityOperations InnerNorm
  HilbertFormCompactness
  AffineMaps EuclideanAffineSmooth CurrentSpaces CurrentProperSupport
  CurrentSplitMapProperSupport CurrentProperSupportMapAgreement
  CurrentPushforwardSealed CurrentPushforwardMapAgreement
  CurrentPushforwardDataIndependence
  CurrentDilation CurrentTranslations EuclideanFundamentalCurrent
  CurrentTangentProperComposition CurrentTangentRescaling
  CurrentTangentFundamentalDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineModel.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation image i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Local Notation Smooth i j :=
  (norm_class_all_orders (hNX i) (hNX j) (Full i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j m (Full i) (hFull i)
    (Full j) T f (image i)).
Local Notation Push i j T f hf hp :=
  (@CurrentPushforward.value R h2 i j m (Full i) (Full j) (hFull i)
    (hFull j) T f (image i) hf hp).

(** Source for [current_tangent_affine_proper]: the affine model
    maps of 4.3.16, pp. 456–457 are proper on the full Euclidean
    source, using their actual continuous affine left inverse. *)
Lemma current_tangent_affine_proper (T : C m) (f : X m -> X n)
    (g : X n -> X m) (hf : Smooth m n f) (hg : Smooth n m g) :
  cancel f g -> Proper m n T f.
Proof.
move=> hCancel.
have hF := norm_class_continuous (hf 0%N).
have hG := norm_class_continuous (hg 0%N).
have hFC : continuous (f : M m -> M n).
  move=> x; exact: (@norm_class_zero_continuous_at R (X m) (X n)
    (NX m) (NX n) (hNX m) (hNX n) (Full m) f x hF Logic.I).
exact: (@current_split_map_proper_on_support R h2 m n m
  (Full m) (Full n) (hFull m) T f g (image m) (image n)
  (fun x _ => hCancel x) hFC hG).
Qed.

Variables (i : Hom (X m) (X n)) (j : Hom (X n) (X m)).
Hypothesis hi : cancel i j.
Local Notation F b := (fun x : X m => b + i x).
Local Notation G b := (fun y : X n => j y - j b).

(** Source for [current_tangent_affine_model_smooth]: the actual
    affine plane parametrisation used by Federer 4.3.16, p. 456. *)
Lemma current_tangent_affine_model_smooth b : Smooth m n (F b).
Proof.
apply: (@euclidean_affine_map_smooth R m n (Full m) (hFull m)).
have [hAff _ _ _] := @affine_isomorphism R (X m) (X n) (hom_as_linear i) b.
exact hAff.
Qed.

(** Source for [current_tangent_affine_model_proper]: properness of
    the affine chart of 4.3.16, p. 456, follows from its linear
    coordinate left inverse. *)
Lemma current_tangent_affine_model_proper (T : C m) b :
  Proper m n T (F b).
Proof.
have hG : Smooth n m (G b).
  apply: (@euclidean_affine_map_smooth R n m (Full n) (hFull n)).
  have [h _ _ _] := @affine_isomorphism R (X n) (X m)
    (hom_as_linear j) (- j b).
  move=> x y a c hac.
  have e v : G b v = - j b + j v by rewrite addrC.
  rewrite !e; exact: h.
apply: (@current_tangent_affine_proper T (F b) (G b)
  (current_tangent_affine_model_smooth b) hG)=> x.
by rewrite (linD (hom_linear j)) (hi x) (addrC (j b) x) addrK.
Qed.
Arguments current_tangent_affine_model_proper : clear implicits.

(** Source for [current_tangent_affine_model]: the actual mass-model
    plane current before recentering in Federer 4.3.16, p. 456.
    Its integer coefficient is applied separately. *)
Definition current_tangent_affine_model b : C n :=
  Push m n E (F b) (current_tangent_affine_model_smooth b)
    (current_tangent_affine_model_proper E b).

(** Source for [current_tangent_affine_model_recenter]: the translation
    tau_{-b} of the original affine plane current in 4.3.16, p. 456. *)
Lemma current_tangent_affine_model_recenter b :
  @current_translation_pushforward R h2 n m (- b)
    (current_tangent_affine_model b) = current_tangent_affine_model 0.
Proof.
pose tr := @euclidean_translation R n (- b).
pose hTr := @current_translation_smooth R n (- b).
have e x : tr (F b x) = F 0 x.
  by rewrite /tr /euclidean_translation addrA addNr !add0r.
have hC : Smooth m n (fun x => tr (F b x)).
  move=> k; apply: (norm_class_domain_agreement _
    (current_tangent_affine_model_smooth 0 k)).
  by move=> x _; rewrite e.
have hP : Proper m n E (fun x => tr (F b x)).
  apply: (@current_proper_support_map_agreement R h2 m n m (Full m)
    (Full n) (hFull m) E (F 0) _ (image m) (image m) _
    (current_tangent_affine_model_proper E 0)).
  by move=> x _; rewrite e.
have eC := @current_tangent_proper_compose R h2 m n n m E
  (F b) tr (current_tangent_affine_model_smooth b) hTr hC
  (current_tangent_affine_model_proper E b) hP
  (@current_translation_proper R h2 n m (- b) (current_tangent_affine_model b)).
apply: eq_trans eC _.
exact: (@current_pushforward_map_agreement R h2 m n m (Full m)
  (Full n) (hFull m) (hFull n) _ (F 0) (image m) (image m) hC
  (current_tangent_affine_model_smooth 0) E hP
  (current_tangent_affine_model_proper E 0) (fun x _ => e x)).
Qed.

(** Source for [current_tangent_affine_model_dilate]: positive dilation
    preserves the whole plane model in Federer 4.3.16, p. 456, by
    linearity of the plane coordinates and the original E^m law. *)
Lemma current_tangent_affine_model_dilate r (hr : 0 < r) :
  @current_dilation R h2 n m r hr (current_tangent_affine_model 0) =
  current_tangent_affine_model 0.
Proof.
pose dX := @current_dilation_map R m r.
pose dY := @current_dilation_map R n r.
pose hdX := @current_dilation_smooth R m r.
pose hdY := @current_dilation_smooth R n r.
pose hI := current_tangent_affine_model_smooth 0.
pose hEI := current_tangent_affine_model_proper E 0.
have eIm : @current_dilation_image R m r = image m := Prop_irrelevance _ _.
have eIn : @current_dilation_image R n r = image n := Prop_irrelevance _ _.
have hDX : Proper m m E dX.
  rewrite -eIm; exact: (@current_dilation_proper R h2 m m r hr E).
have hDY : Proper n n (current_tangent_affine_model 0) dY.
  rewrite -eIn; exact: (@current_dilation_proper R h2 n m r hr
    (current_tangent_affine_model 0)).
have e x : dY (F 0 x) = F 0 (dX x).
  by rewrite !add0r /dY /dX !current_dilation_mapE
    (linZ (hom_linear i)).
have hA : Smooth m n (fun x => dY (F 0 x)).
  move=> k; exact: (@norm_class_compose_on R (X m) (X n) (X n)
    (NX m) (NX n) (NX n) (hNX m) (hNX n) (hNX n) (Full m) (Full n)
    (F 0) dY k (image m) (hI k) (hdY k)).
have hB : Smooth m n (fun x => F 0 (dX x)).
  move=> k; exact: (@norm_class_compose_on R (X m) (X m) (X n)
    (NX m) (NX m) (NX n) (hNX m) (hNX m) (hNX n) (Full m) (Full m)
    dX (F 0) k (image m) (hdX k) (hI k)).
pose inv (y : X n) := r^-1 *: j y.
have hInv : Smooth n m inv.
  apply: (@euclidean_affine_map_smooth R n m (Full n) (hFull n)).
  exact: (@affine_map_scale R (X n) (X m) r^-1 (hom_as_linear j)
    (linear_affine_map (hom_as_linear j))).
have hAInv : cancel (fun x => dY (F 0 x)) inv.
  move=>x; rewrite /inv /dY current_dilation_mapE add0r
    (linZ (hom_linear j)) hi scalerA mulVf ?scale1r //.
  exact: lt0r_neq0 hr.
have hPA := @current_tangent_affine_proper E _ inv hA hInv hAInv.
have hPB : Proper m n E (fun x => F 0 (dX x)).
  exact: (@current_proper_support_map_agreement R h2 m n m (Full m)
    (Full n) (hFull m) E _ _ (image m) (image m) (fun x _ => e x) hPA).
have eA := @current_tangent_proper_compose R h2 m n n m E
  (F 0) dY hI hdY hA hEI hPA hDY.
pose DE := Push m m E dX hdX hDX.
have eDE : DE = E.
  apply: (eq_trans _ (@current_tangent_fundamental_dilation R h2 m r hr)).
  exact: current_pushforward_data_independent.
have hPB' := current_tangent_affine_model_proper DE 0.
have eB := @current_tangent_proper_compose R h2 m m n m E
  dX (F 0) hdX hI hB hDX hPB hPB'.
have eDY : @current_dilation R h2 n m r hr (current_tangent_affine_model 0) =
    Push n n (current_tangent_affine_model 0) dY hdY hDY.
  exact: current_pushforward_data_independent.
rewrite eDY eA.
have eAB := @current_pushforward_map_agreement R h2 m n m (Full m)
  (Full n) (hFull m) (hFull n) _ _ (image m) (image m) hA hB
  E hPA hPB (fun x _ => e x).
rewrite eAB -eB.
clear eB.
move: hPB'.
change (forall hp : Proper m n DE (F 0),
  Push m n DE (F 0) hI hp = Push m n E (F 0) hI hEI).
rewrite eDE.
by move=> hp; rewrite (Prop_irrelevance hp hEI).
Qed.

(** Source for [current_tangent_affine_model_rescale]: the exact
    homogeneous affine-plane case of Federer 4.3.17(1), p. 457. *)
Theorem current_tangent_affine_model_rescale b r (hr : 0 < r) :
  @current_tangent_rescale R h2 n m b r hr
    (current_tangent_affine_model b) = current_tangent_affine_model 0.
Proof.
by rewrite /current_tangent_rescale current_tangent_affine_model_recenter
  current_tangent_affine_model_dilate.
Qed.
End CurrentTangentAffineModel.
