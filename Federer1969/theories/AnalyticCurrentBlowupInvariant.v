(** Federer (1969), 4.3.18, p. 459. The simultaneous time and
    space dilations fix the oriented current of the blowup block.
    The square of the action of the positive square root fixes
    either of the two orientations of the connected block. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassZeroTopology NormDiffeomorphismUP HausdorffMeasure
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldDiffeomorphismCurrentProper SmoothFormPullbackComposition
  CurrentCoefficientNorms CurrentSpaces CurrentProperSupport CurrentSplitMapProperSupport
  CurrentPushforwardSealed CurrentPushforwardLinear CurrentPushforwardCompositionParameters
  CurrentCompositeProperness CurrentPushforwardDataIndependence CurrentLipschitzPushforwardSmooth
  CurrentProperSupportMapAgreement CurrentPushforwardMapAgreement
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupAction SubmanifoldOrientationAutomorphismSign.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupInvariant.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation Range := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation C := (@current_space R h2 d Full hFull m).
Local Notation a := (@analytic_blowup_action R n).
Local Notation hA r := (@analytic_blowup_action_class R n r).
Local Notation Proper Q f := (@is_current_proper_on_support R h2 d d m Full hFull Full Q f Range).

(** Source for [analytic_blowup_action_proper]: the linear
    automorphism on p. 459 in Federer 4.3.18 is proper on
    every current support, by 4.1.7, p. 359. *)
Lemma analytic_blowup_action_proper r (hr : 0 < r) (S : C) : Proper S (a r).
Proof.
have hCont : continuous (a r : XT -> XT).
  move=> x; exact: (@norm_class_zero_continuous_at R X X N N hN hN Full (a r) x
    (norm_class_continuous (hA r 0%N)) Logic.I).
apply: (@current_split_map_proper_on_support R h2 d d m Full Full hFull S
  (a r) (a r^-1) Range Range _ hCont (norm_class_continuous (hA r^-1 0%N))).
by move=> x _; rewrite analytic_blowup_action_composite mulVf ?analytic_blowup_action_one ?gt_eqF.
Qed.
Local Notation Img r hr Q := (@CurrentPushforward.value R h2 d d m Full Full hFull hFull Q
  (a (r)%R) Range (hA (r)%R) (@analytic_blowup_action_proper (r)%R hr Q)).

(** Source for [analytic_blowup_action_image]: the pushforward
    by the linear action in Federer 4.3.18, p. 459, considered
    as a linear operator by 4.1.7, p. 359. *)
Definition analytic_blowup_action_image (r : R) (hr : 0 < r) : Hom C C.
Proof.
apply: (@HomMap R C C (fun S => Img r hr S)); apply/asboolP=> c S T.
exact: (@current_pushforward_linear R h2 d d m Full Full hFull hFull (a r) Range
  (hA r) c S T (@analytic_blowup_action_proper r hr S) (@analytic_blowup_action_proper r hr T)
  (@analytic_blowup_action_proper r hr (c*:S+T))).
Defined.

Local Lemma blowup_action_image_composition r s (hr : 0 < r) (hs : 0 < s)
    (hrs : 0 < r*s) (S : C) : Img r hr (Img s hs S) = Img (r*s) hrs S.
Proof.
have e : (fun x => a r (a s x)) = a (r*s) by apply: funext=> x; exact: analytic_blowup_action_composite.
pose GF := (fun x => a r (a s x)).
pose rg := @current_smooth_composite_image R d d d Full Full Full (a s) (a r) Range Range.
pose hGF := @current_smooth_composite_class R d d d Full Full (a s) (a r) Range (hA s) (hA r).
have hpGF : @is_current_proper_on_support R h2 d d m Full hFull Full S GF rg.
  apply: (@current_proper_support_map_agreement R h2 d d m Full Full hFull S (a (r*s)) GF Range rg).
  - move=> x _; exact: esym (analytic_blowup_action_composite r s x).
  - exact: (@analytic_blowup_action_proper (r*s) hrs S).
have h := @current_pushforward_composition_parameters R h2 d d d m Full Full Full
  hFull hFull hFull (a s) (a r) Range Range (hA s) (hA r) S hpGF
  (@analytic_blowup_action_proper s hs S) (@analytic_blowup_action_proper r hr (Img s hs S)).
exact: (eq_trans (esym h) (@current_pushforward_map_agreement R h2 d d m Full Full hFull hFull
  GF (a (r*s)) rg Range hGF (hA (r*s)) S hpGF (@analytic_blowup_action_proper (r*s) hrs S)
  (fun x _ => analytic_blowup_action_composite r s x))).
Qed.

Local Lemma blowup_action_image_one (S : C) : Img 1 ltr01 S = S.
Proof.
have e : a 1 = id by apply: funext=> x; exact: analytic_blowup_action_one.
pose hf := hA 1.
pose hp := @analytic_blowup_action_proper 1 ltr01 S.
change (@CurrentPushforward.value R h2 d d m Full Full hFull hFull S (a 1) Range hf hp = S).
move: hf hp; rewrite e=> hf hp.
exact: current_support_proper_identity_pushforward.
Qed.

Variable B : set Y.
Local Notation A := [set w | 0 < @analytic_blowup_time R n w /\ B (@analytic_blowup_product R n w)].
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 d m)).
Variable eta : set_type (A : set XT) -> VT.
Hypothesis hEta : @is_submanifold_orienting_field R h2 d m A eta.
Hypothesis hAman : @is_euclidean_submanifold R d m 1%N A.
Hypothesis hAC : @connected XT A.
Hypothesis hAF : forall K : set XT, compact K -> K `<=` Full ->
  (@hausdorff_measure R XT m (A `&` K) < +oo)%E.
Hypothesis hM : (0<m)%N.
Variable S : C.
Hypothesis hS : @is_submanifold_orientation_current R h2 d m Full hFull A eta S.

(** Source for [analytic_blowup_oriented_current_invariant]:
    alpha#S=S in Federer 4.3.18, p. 459. Since a positive
    scale has a positive square root, the sign is positive. *)
Theorem analytic_blowup_oriented_current_invariant r (hr : 0 < r) :
  analytic_blowup_action_image hr S = S.
Proof.
pose s := Num.sqrt r.
have hs0 : 0 <= s := sqrtr_ge0 r.
have es : s*s = r by rewrite /s -expr2 sqr_sqrtr ?ltW.
have hs : 0 < s.
  rewrite lt0r hs0 andbT; apply/negP=> /eqP h0.
  by move: hr; rewrite -es h0 mul0r ltxx.
pose hD := @analytic_blowup_action_diffeomorphism R n s hs.
have hE := @analytic_blowup_action_block R n B s hs.
pose hDom := @norm_diffeomorphism_maps R X X N N hN hN Full Full (a s) (a s^-1) 1%N hD.
pose hp : @is_current_proper_on_support R h2 d d m Full hFull Full S (a s) hDom :=
  @submanifold_diffeomorphism_current_proper R h2 d m Full Full hFull (a s) (a s^-1) hD S.
have hSgn := @submanifold_orientation_automorphism_sign R h2 d m Full A hFull
  (subsetT A) hAman hAC hAF hM eta hEta S hS (a s) (a s^-1) hD (hA s) hE hp.
have hImage : @CurrentPushforward.value R h2 d d m Full Full hFull hFull S (a s) hDom (hA s) hp =
    Img s hs S := current_pushforward_data_independent _ _ _ _ _.
rewrite hImage in hSgn.
have hss : 0 < s*s := mulr_gt0 hs hs.
have hComp := @blowup_action_image_composition s s hs hs hss S.
have eImg : Img (s*s) hss S = Img r hr S.
  by clear hComp; move: hss; rewrite es=> hs'; rewrite (Prop_irrelevance hs' hr).
change (Img r hr S = S); rewrite -eImg -hComp.
case: hSgn=> hSgn; rewrite hSgn; first exact hSgn.
change (hom_as_linear (analytic_blowup_action_image hs) (-S) = S).
by rewrite linearN; change (- Img s hs S = S); rewrite hSgn opprK.
Qed.
End AnalyticCurrentBlowupInvariant.
