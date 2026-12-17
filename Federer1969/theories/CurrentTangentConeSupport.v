(** Federer (1969), 4.3.16, p. 456: the support of a tangent
    current lies in the tangent cone to the original support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormBoundedLinearTopology MetricClosedBalls
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry CurrentSupportAgreement
  TangentConeUP CurrentTangentRescaling CurrentTangentSequence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentConeSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation DT := (@current_test_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation testSpt := (@current_test_support R h2 n m Full hFull).
Local Notation ev := (@current_value R h2 n Full hFull m).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Seq := (@is_current_local_flat_sequence_limit R h2 n m).

(** Source for [current_tangent_sequence_support]: the support
    inclusion in Federer 4.3.16, p. 456, follows from the set
    tangent definition of 3.1.21, p. 233. Each rescaled support
    is in the image of the original support, by 4.1.7, p. 359. *)
Lemma current_tangent_sequence_support (T Q : C) (b : X)
    (r : nat -> R) (hr : forall j, 0 < r j) :
  current_tangent_scales_escape r ->
  Seq (fun j => Rescale b (r j) (hr j) T) Q ->
  spt Q `<=` norm_tangent_cone N (spt T) b.
Proof.
move=> hEscape hLimit v hv.
apply: contrapT=> hNot.
have [e [he hNone]] : exists e : R, 0 < e /\
    ~ (exists (x : X) (s : R), spt T x /\ 0 < s /\ N (x-b) < e /\ N (s*:(x-b)-v) < e).
  apply: contrapT=> h; apply: hNot=> e he.
  apply: contrapT=> he'; apply: h; by exists e.
pose W : set XT := [set y | mdist (v : XT) y < e].
have hW : open W := @metric_open_ball_open R XT v e.
have hvW : W v.
  by change (mdist (v : XT) v < e); rewrite real_norm_metric_distanceE subrr (real_seminorm_zero hN.1).
pose L := (N v+e)/e + 1.
have hSe : 0 < N v+e.
  have hSum : 0+e <= N v+e by rewrite lerD2r; exact: (real_seminorm_nonnegative hN.1 v).
  by rewrite add0r in hSum; exact: lt_le_trans he hSum.
have hL : 0 < L := addr_gt0 (divr_gt0 hSe he) ltr01.
have [I hI] := hEscape L hL.
have hOff j : (I <= j)%N -> spt (Rescale b (r j) (hr j) T) `<=` ~` W.
  move=> hj y hy hyW.
  have [x hx eY] := @current_tangent_rescale_support R h2 n m b (r j) (hr j) T y hy.
  have hY : N (r j *: (x-b) - v) < e.
    by move: hyW; rewrite /W /= real_norm_metric_distanceE -eY (real_seminorm_subtract hN.1).
  have hNorm : N (r j *: (x-b)) < N v+e.
    have hi := real_seminorm_triangle hN.1 v (r j*:(x-b)-v).
    rewrite subrKC in hi.
    have hStrict : N v + N (r j*:(x-b)-v) < N v + e by rewrite ltrD2l.
    exact: (le_lt_trans hi hStrict).
  have hR : N v+e < r j * e.
    rewrite -ltr_pdivrMr //.
    apply: lt_le_trans _ (hI j hj).
    by rewrite /L ltrDl ltr01.
  have hSmall := lt_trans hNorm hR.
  rewrite (real_seminorm_scale hN.1) (gtr0_norm (hr j)) ltr_pM2l // in hSmall.
  apply: hNone; exists x, (r j).
  exact: (conj hx (conj (hr j) (conj hSmall hY))).
have hQ : forall phi : DT, testSpt phi `<=` W -> ev Q phi = ev (0 : C) phi.
  move=> phi hPhi; rewrite linear0.
  case h0: (ev Q phi == 0); first exact/eqP.
  have hpos : 0 < `|ev Q phi| by rewrite normr_gt0 h0.
  have [J hJ] := current_local_flat_sequence_limit_weak hLimit phi hpos.
  pose j := maxn I J.
  have h := hJ j (leq_maxr I J).
  have hz : ev (Rescale b (r j) (hr j) T) phi = 0.
    by apply: current_test_disjoint_support_zero=> y hy hY; exact: hOff j (leq_maxl I J) y hy (hPhi y hY).
  by rewrite hz sub0r normrN ltxx in h.
have hOutside := @current_support_difference_agreement R h2 n m Full hFull Q 0 W hW hQ.
rewrite subr0 in hOutside.
exact: (hOutside v hv).2 hvW.
Qed.

(** Source for [federer_4_3_16_tangent_support]: the support
    of every oriented tangent cone satisfies the inclusion in
    Federer 4.3.16, p. 456. *)
Theorem federer_4_3_16_tangent_support (T Q : C) (b : X) :
  @is_oriented_tangent_cone R h2 n m T b Q ->
  spt Q `<=` norm_tangent_cone N (spt T) b.
Proof.
move=> [_ [_ [_ [r [hr [hEscape hLimit]]]]]].
exact: current_tangent_sequence_support hEscape hLimit.
Qed.
End CurrentTangentConeSupport.
