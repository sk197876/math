(** Federer (1969), 4.3.17(1), p. 457. Recentering the affine
    parameterization at a different point of the same plane
    preserves the actual oriented affine current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdditiveGroup RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentProperSupport CurrentPushforwardSealed
  CurrentPushforwardDataIndependence CurrentProperSupportMapAgreement
  CurrentTranslations EuclideanFundamentalCurrent CurrentTangentAffineModel
  CurrentTangentFundamentalTranslation CurrentTangentProperComposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineReparameterization.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation Im i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Variables (i : Hom (X m) (X n)) (k : Hom (X n) (X m)).
Hypothesis hi : cancel i k.
Local Notation Model b := (@current_tangent_affine_model R h2 n m i k hi b).

(** Source for [current_tangent_affine_recenter_parameter]:
    Changing the origin of the source coordinates leaves the affine model of
    4.3.16, p. 456, unchanged. *)
Lemma current_tangent_affine_recenter_parameter (b : X n) x :
  Model (b+i x) = Model b.
Proof.
pose c := b+i x.
pose f (z : X m) := b+i z.
pose g (z : X m) := c+i z.
pose t := @euclidean_translation R m x.
have e : (fun z => f (t z)) = g.
  apply: funext=> z; by rewrite /t /euclidean_translation /f /g /c linearD
  addrA.
have hTr := @current_translation_smooth R m x.
have hF := @current_tangent_affine_model_smooth R n m i b.
have hG := @current_tangent_affine_model_smooth R n m i c.
have hC : norm_class_all_orders (hNX m) (hNX n) (Full m) (fun z => f (t z)).
  by rewrite e.
have hPT := @current_translation_proper R h2 m m x E.
have hPC : @is_current_proper_on_support R h2 m n m (Full m) (hFull m)
  (Full n) E (fun z => f (t z)) (Im m).
  rewrite e; exact: (@current_tangent_affine_model_proper R h2 n m i k hi E c).
pose E' := @CurrentPushforward.value R h2 m m m (Full m) (Full m)
  (hFull m) (hFull m) E t (Im m) hTr hPT.
have eE : E' = E.
  rewrite -(@current_tangent_fundamental_translation R h2 m x)
    /E' /current_translation_pushforward.
  exact: current_pushforward_data_independent.
have hPS := @current_tangent_affine_model_proper R h2 n m i k hi E' b.
have hCompose := @current_tangent_proper_compose R h2 m m n m E
  t f hTr hF hC hPT hPC hPS.
change (@CurrentPushforward.value R h2 m n m (Full m) (Full n)
  (hFull m) (hFull n) E' f (Im m) hF hPS =
  @CurrentPushforward.value R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) E (fun z => f (t z)) (Im m) hC hPC) in hCompose.
move: hPS hCompose; rewrite eE => hPS hCompose.
have eLeft : @CurrentPushforward.value R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) E f (Im m) hF hPS = Model b.
  rewrite /current_tangent_affine_model.
  exact: current_pushforward_data_independent.
have eRight : @CurrentPushforward.value R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) E (fun z => f (t z)) (Im m) hC hPC = Model c.
  clear hCompose.
  move: hC hPC; rewrite e => hC hPC.
  rewrite /current_tangent_affine_model.
  exact: current_pushforward_data_independent.
exact: eq_trans (esym eRight) (eq_trans (esym hCompose) eLeft).
Qed.
End CurrentTangentAffineReparameterization.
