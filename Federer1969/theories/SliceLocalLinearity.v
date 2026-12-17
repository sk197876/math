(** Federer (1969), 4.3.1, pp. 435–437, and 4.3.20, p. 460.
    The pointwise slice on locally flat currents respects
    linear combinations whenever the individual slices exist.
    Each test reduces the calculation to compact flat images. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentEvaluation CurrentContraction SmoothTestSpaces FlatCurrentsUP FlatCurrentUnion
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic CurrentFlatPushforwardZero LipschitzUP
  MapSliceDefinition MapSliceTopAction MapSliceBallForm MapSliceLocalFlat SlicePropertiesFlat SliceLocalTestLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceLocalLinearity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R i))).
Local Notation Full := (@setT (X n)).
Local Notation hFull := (fun x : X n => fun _ : True => @norm_full_domain_interior R (X n) (NX n) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT := (@current_test_space R h2 N U hU k).
Local Notation cTest psi := (@current_contraction R h2 N k n U hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k) psi)).
Variable f : X N -> X n.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Local Notation Range := (fun (x : X N) (_ : U x) => (Logic.I : True)).
Local Notation Loc := (@is_locally_flat_current R h2 N (k+n) U hU).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 N n n U Full hU hFull f Range hf).
Local Notation hTest T hT psi := (@slice_local_test_contraction_flat R h2 N n k U hU T hT psi).
Local Notation Quot T hT := (@slice_local_test_quotient R h2 N n k U hU f hf T hT).
Local Notation Slice T hT := (@is_map_slice_local_at R h2 N n k U hU f hf T hT).

Local Lemma local_slice_quotient_linear c (T S : C (k+n)) (hT : Loc T) (hS : Loc S)
    (hTS : Loc (c*:T+S)) (psi : DT) y r :
  Quot (c*:T+S) hTS psi y r = c*Quot T hT psi y r+Quot S hS psi y r.
Proof.
pose P := cTest psi T.
pose Q := cTest psi S.
pose H := cTest psi (c*:T+S).
pose hP := hTest T hT psi.
pose hQ := hTest S hS psi.
pose hH := hTest (c*:T+S) hTS psi.
have eH : H=c*:P+Q by rewrite /H /P /Q linearP.
pose hSum := @flat_current_linear_combination R h2 N n U hU c P Q hP hQ.
have eI := @current_flat_lipschitz_pushforward_congruence R h2 N n n U Full hU hFull
  f Range hf H (c*:P+Q) hH hSum eH.
have eL := @current_flat_lipschitz_pushforward_linear R h2 N n n U Full hU hFull
  f Range hf c P Q hP hQ.
have hPF := (@CurrentFlatLipschitzPushforward.laws R h2 N n n U Full hU hFull f Range hf P hP).1.
have hQF := (@CurrentFlatLipschitzPushforward.laws R h2 N n n U Full hU hFull f Range hf Q hQ).1.
rewrite /slice_local_test_quotient -/H -/P -/Q -/hH -/hP -/hQ eI eL.
rewrite (map_slice_top_action_linear c (map_slice_ball_form_baire h2 y r) hPF hQF).
by ring.
Qed.

(** Source for [slice_local_linearity]: the linear slice action
    of Federer 4.3.1, p. 436, on the local slices of p. 437. *)
Theorem slice_local_linearity c (T S : C (k+n)) (hT : Loc T) (hS : Loc S)
    (hTS : Loc (c*:T+S)) (A B : C k) y :
  Slice T hT y A -> Slice S hS y B -> Slice (c*:T+S) hTS y (c*:A+B).
Proof.
move=> hA hB.
have hAL := (@slice_local_at_limits R h2 N n k U hU f hf T hT y A).1 hA.
have hBL := (@slice_local_at_limits R h2 N n k U hU f hf S hS y B).1 hB.
apply: (@slice_local_at_limits R h2 N n k U hU f hf (c*:T+S) hTS y (c*:A+B)).2=> psi.
have eFun : (fun r => Quot (c*:T+S) hTS psi y r) =
    (fun r => c*Quot T hT psi y r+Quot S hS psi y r).
  by apply: funext=> r; exact: local_slice_quotient_linear.
rewrite eFun linearP hom_addE hom_scaleE.
exact: (@slice_radial_limit_linear R _ _ _ _ c (hAL psi) (hBL psi)).
Qed.

(** Source for [slice_local_at_source_congruence]: the same
    original current and its local slice in Federer 4.3.1, p. 437. *)
Lemma slice_local_at_source_congruence (T S : C (k+n)) (hT : Loc T) (hS : Loc S) y Z :
  T=S -> Slice T hT y Z -> Slice S hS y Z.
Proof. by move=> e; subst S; rewrite (Prop_irrelevance hS hT). Qed.

(** Source for [slice_local_zero]: the zero current has the
    zero local slice at each point, by the quotient defining
    the slice in Federer 4.3.1, pp. 435–437. *)
Lemma slice_local_zero (h0 : Loc 0) y : Slice 0 h0 y 0.
Proof.
apply: (@slice_local_at_limits R h2 N n k U hU f hf 0 h0 y 0).2=> psi.
pose P := cTest psi 0.
pose hP := hTest 0 h0 psi.
have eP : P = 0 by rewrite /P linear0.
have eI := @current_flat_lipschitz_pushforward_congruence R h2 N n n U Full hU hFull
  f Range hf P 0 hP (@flat_current_zero R h2 N n U hU) eP.
have hFlat : @is_flat_current R h2 n n Full hFull 0 := @flat_current_zero R h2 n n Full hFull.
have eQuot r : Quot 0 h0 psi y r = 0.
  rewrite /slice_local_test_quotient -/P -/hP eI current_flat_lipschitz_pushforward_zero.
  have h := @map_slice_top_action_linear R h2 n 1 0 0 (map_slice_ball_form h2 y r)
    (map_slice_ball_form_baire h2 y r) hFlat hFlat.
  rewrite scale1r add0r mul1r in h.
  have hz : map_slice_top_action (0 : @current_space R h2 n Full hFull n) (map_slice_ball_form h2 y r)=0 by lra.
  by rewrite hz !mulr0.
have eF : (fun r => Quot 0 h0 psi y r) = (fun _ : R => 0) by apply: funext.
rewrite eF linear0 hom_zeroE.
move=> a ha; exists a; split=> // _ _ _.
by rewrite subr0 normr0.
Qed.

(** Source for [slice_local_scale]: scalar multiplication of
    the local slice in the test action of Federer 4.3.1, p. 437. *)
Corollary slice_local_scale c (T : C (k+n)) (hT : Loc T) (hC : Loc (c*:T)) y Z :
  Slice T hT y Z -> Slice (c*:T) hC y (c*:Z).
Proof.
move=> hZ.
have h0 : Loc (0 : C (k+n)) by move=> a; rewrite linear0; exact: flat_current_zero.
have hS : Loc (c*:T+0) by rewrite addr0.
have h := @slice_local_linearity c T 0 hT h0 hS Z 0 y hZ (slice_local_zero h0 y).
rewrite [c*:Z+0]addr0 in h.
exact: (@slice_local_at_source_congruence (c*:T+0) (c*:T) hS hC y (c*:Z) (addr0 _) h).
Qed.
End SliceLocalLinearity.
