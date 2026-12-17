(** Federer (1969), 4.3.20, pp. 460–461. A proper smooth
    source change and an isometric target change carry every
    existing local slice to the corresponding signed image.
    The proof compares the original ball quotients on compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  ProperMapUP LipschitzUP LipschitzBasic MetricLocalLipschitzComposition EuclideanLinearMaps Hom
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentContraction CurrentProperSupport
  CurrentPushforwardSealed CurrentPushforwardProjection CurrentPushforwardCongruence
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentLipschitzPushforwardExtensional CurrentFlatSmoothPushforward
  SmoothTestSpaces SmoothFormPullbackSealed CurrentWholeProperPullbackTest
  FlatCurrentsUP MapSliceLocalFlat SlicePropertiesMass SliceLocalTestLimits SliceIsometricBallAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceLocalIsometricCovariance.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (NX i) x).
Local Notation iU i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i d := (@current_space R h2 i (U i) (hU i) d).
Local Notation DT i d := (@current_test_space R h2 i (U i) (hU i) d).
Local Notation ev i d := (@current_value R h2 i (U i) (hU i) d).
Local Notation inc i d := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) d)).
Local Notation Lip i j := (@is_locally_metric_lipschitz R (XT i) (XT j) (U i)).
Local Notation LFlat := (@is_locally_flat_current R h2 N (k+n) (U N) (hU N)).
Local Notation contract psi := (@current_contraction R h2 N k n (U N) (hU N) (inc N k psi)).
Local Notation hContract T hT psi := (@slice_local_test_contraction_flat R h2 N n k (U N) (hU N) T hT psi).

Variables G : X N -> X N.
Hypotheses (hGS : norm_class_all_orders (hNX N) (hNX N) (U N) G) (hG : Lip N N G).
Hypothesis hGP : @is_proper_map (XT N) (XT N) G.
Hypothesis hP : forall d (S : C N d), @is_current_proper_on_support R h2 N N d
  (U N) (hU N) (U N) S G (iU N).
Local Notation GP d S := (@CurrentPushforward.value R h2 N N d (U N) (U N)
  (hU N) (hU N) S G (iU N) hGS (@hP (d)%N (S)%R)).
Local Notation pb d := (@SmoothFormPullback.operator R h2 N N d (U N) (U N) (hU N) (hU N) G (iU N) hGS).
Variables H Hi : X n -> X n.
Hypotheses (hH' : @is_metric_lipschitz R (XT n) (XT n) (U n) H)
  (hLeft : cancel H Hi) (hRight : cancel Hi H)
  (hDist : forall x y, @mdist R (XT n) (H x) (H y) = @mdist R (XT n) x y).
Local Notation hH := (@metric_lipschitz_is_local R (XT n) (XT n) (U n) H hH').
Variable σ : R.
Hypothesis hSign : forall x (D : Hom (X n) (X n)), has_norm_differential (NX n) (NX n) (U n) H x D ->
  Num.sg (@euclidean_det R n (hom_as_linear D)) = σ.
Local Notation GF := (@CurrentFlatLipschitzPushforward.value R h2 N N n (U N) (U N) (hU N) (hU N) G (iU N) hG).
Local Notation HF := (@CurrentFlatLipschitzPushforward.value R h2 n n n (U n) (U n) (hU n) (hU n) H (iU n) hH).

Variables f f' : X N -> X n.
Hypotheses (hf : Lip N n f) (hf' : Lip N n f') (hMap : forall x, f' (G x) = H (f x)).
Local Notation F1 := (@CurrentFlatLipschitzPushforward.value R h2 N n n (U N) (U n) (hU N) (hU n) f (iU N) hf).
Local Notation F2 := (@CurrentFlatLipschitzPushforward.value R h2 N n n (U N) (U n) (hU N) (hU n) f' (iU N) hf').
Variables T S : C N (k+n).
Hypotheses (hT : LFlat T) (hS : LFlat S) (hGSlice : GP (k+n) T = S).

Local Lemma slice_isometric_contraction_image (psi chi : DT N k)
    (hChi : inc N k chi = pb k (inc N k psi)) :
  F2 (contract psi S) (hContract S hS psi) =
  HF (F1 (contract chi T) (hContract T hT chi))
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N n n (U N) (U n) (hU N) (hU n)
      f (iU N) hf (contract chi T) (hContract T hT chi))).
Proof.
pose P := contract chi T.
pose hPF := hContract T hT chi.
pose Q := contract psi S.
pose hQF := hContract S hS psi.
have hProjection : GP n P = Q.
  pose P' := @current_contraction R h2 N k n (U N) (hU N) (pb k (inc N k psi)) T.
  pose hP' := @current_pushforward_smooth_contraction_proper R h2 N N k n (U N) (U N) (hU N) (hU N)
    T G (iU N) hGS (@hP (k+n) T) (inc N k psi).
  have eP : P = P' by rewrite /P /P' hChi.
  have eImg := @current_pushforward_current_congruence R h2 N N n (U N) (U N) (hU N) (hU N)
    G (iU N) hGS P P' (@hP n P) hP' eP.
  have h := @current_pushforward_smooth_projection R h2 N N k n (U N) (U N) (hU N) (hU N)
    T G (iU N) hGS (@hP (k+n) T) (inc N k psi).
  exact: (eq_trans eImg (eq_trans h (congr1 (contract psi) hGSlice))).
have hFlatG : GF P hPF = GP n P.
  exact: (@current_flat_lipschitz_pushforward_smooth R h2 N N n (U N) (U N) (hU N) (hU N)
    G (iU N) hG P hPF hGS (@hP n P)).
pose hGFlat := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 N N n (U N) (U N) (hU N) (hU N)
  G (iU N) hG P hPF).
have eL := @current_flat_lipschitz_pushforward_congruence R h2 N n n (U N) (U n) (hU N) (hU n)
  f' (iU N) hf' (GF P hPF) Q hGFlat hQF (eq_trans hFlatG hProjection).
pose hGf' := @metric_local_lipschitz_composition R (XT N) (XT N) (XT n) (U N) (U N) G f' (iU N) hG hf'.
pose hfH := @metric_local_lipschitz_composition R (XT N) (XT n) (XT n) (U N) (U n) f H (iU N) hf hH.
have hL := @current_flat_lipschitz_pushforward_composition R h2 N N n n (U N) (U N) (U n) (hU N) (hU N) (hU n)
  G f' (iU N) (iU N) hG hf' P hPF.
have hR := @current_flat_lipschitz_pushforward_composition R h2 N n n n (U N) (U n) (U n) (hU N) (hU n) (hU n)
  f H (iU N) (iU n) hf hH P hPF.
have hC := @current_flat_lipschitz_pushforward_domain_agreement R h2 N n n (U N) (U n) (hU N) (hU n)
  (fun x => f' (G x)) (fun x => H (f x)) (iU N) (iU N) hGf' hfH (fun x _ => hMap x) P hPF.
exact: (eq_trans (esym eL) (eq_trans (esym hL) (eq_trans hC hR))).
Qed.

Local Notation Q1 := (@slice_local_test_quotient R h2 N n k (U N) (hU N) f hf T hT).
Local Notation Q2 := (@slice_local_test_quotient R h2 N n k (U N) (hU N) f' hf' S hS).

(** Source for [slice_local_isometric_covariance]: the
    swap and translation of the original local slices in
    Federer 4.3.20, pp. 460–461. *)
Theorem slice_local_isometric_covariance y (Z : C N k) :
  @is_map_slice_local_at R h2 N n k (U N) (hU N) f hf T hT y Z ->
  @is_map_slice_local_at R h2 N n k (U N) (hU N) f' hf' S hS (H y) (σ *: GP k Z).
Proof.
move=> hZ.
have hLim := (@slice_local_at_limits R h2 N n k (U N) (hU N) f hf T hT y Z).1 hZ.
apply: (@slice_local_at_limits R h2 N n k (U N) (hU N) f' hf' S hS (H y) (σ *: GP k Z)).2=> psi.
have [chi hChi] := @current_whole_proper_pullback_test R h2 N N k G hGS psi hGP.
have eVal := @current_whole_pullback_action R h2 N N k G hGS Z psi chi (@hP k Z) hChi.
have hImage := slice_isometric_contraction_image hChi.
have hQuot r : Q2 psi (H y) r = σ * Q1 chi y r.
  rewrite /slice_local_test_quotient hImage.
  rewrite (@slice_isometric_ball_action R h2 n H Hi hLeft hRight hDist hH' σ hSign).
  by ring.
have hQ : (fun r => Q2 psi (H y) r) = (fun r => σ * Q1 chi y r) by apply: funext.
rewrite hQ current_value_scale eVal.
exact: slice_radial_limit_scale (hLim chi).
Qed.
End SliceLocalIsometricCovariance.
