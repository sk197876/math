(** MK2, Lemma 7.6. Scale a compact smooth cutoff with
    the plateau on the quarter-ball and support in the half-ball.
    The fixed cutoff supplies uniform constants for the derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormedTopology InnerMetric HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormClassOneUP NormClassOneLaws NormRegularity NormClassZeroTopology NormCompactFunctionBound
  NormAffineDilationDifferentials
  NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherDifferentialSupport
  NormSmoothFields ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  EllipticRadiusCutoff CompactSupportFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaRegularityCutoff.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).
Local Notation DN f j x z := (has_norm_higher_differential NX ev ZN setT f j x z).

Theorem mk2_7_6_scaled_area_regularity_cutoff :
  exists A : nat -> R, (forall j, 0 < A j) /\
  forall r, 0 < r ->
    exists (phi : X -> R^o) (D : forall j, X -> Z j) (K : set XT),
      norm_class_all_orders GX GS setT phi /\ compact K /\
      K `<=` [set x : XT | NX x < r/2] /\
      (forall x, ~ K x -> phi x = 0) /\
      (forall x, 0 <= phi x <= 1) /\
      (forall x, NX x <= 3*r/8 -> phi x = 1) /\
      forall j x, DN phi j x (D j x) /\ ZN j (D j x) <= A j*(r^+j)^-1.
Proof.
have h3 : 0 < (3/8:R) by rewrite divr_gt0 ?ltr0n.
have h16 : 0 < (1/16:R) by rewrite divr_gt0 ?ltr0n.
have hGap : (1/16:R) < 1/2-3/8 by lra.
have [phi [l [hClass [hBounds [hOne [hK [hKU _]]]]]]] :=
  @elliptic_radius_cutoff_exists R m 0 (3/8) (1/2) (1/16) h3 h16 hGap.
pose K := @real_function_support R XT phi.
have hOff x : ~ K x -> phi x = 0 := @real_function_zero_off_support R XT phi x.
have [D hD] := @norm_smooth_fields_exist R X R^o NX NS GX GS setT phi hClass.
have hClosed : @closed XT K := compact_closed (@metric_hausdorff R XT) hK.
have hOpen : @open XT (~` K) := closed_openC hClosed.
have hI y (hy : ~ K y) : norm_domain_interior NX (~` K) y.
  apply: (@norm_domain_interior_neighbourhood R X NX GX (~` K) y).2.
  by rewrite openE in hOpen; exact: hOpen y hy.
have hBoundsD j : exists M, 0 < M /\ forall x, ZN j (D j x) <= M.
  pose hNj := continuous_multilinear_norm_is_norm GS (hZ j).
  have [M [hM hB]] := @norm_class_zero_compact_bounded R X (Z j) NX (ZN j)
    GX hNj setT K (D j) hK (fun _ _ => Logic.I) (hD j).2.
  exists M; split; first exact hM.
  move=> x; case: (pselect (K x))=> hx; first exact: hB.
  have h0 := @norm_higher_differential_locally_zero R X R^o NX NS GX GS Z ev ZN hZ
    (~` K) phi j x hI hOff hx.
  have e := norm_higher_differential_unique GX GS hZ ((hD j).1 x Logic.I) h0.
  by rewrite e (real_seminorm_zero hNj.1) ltW.
have [A hA] := choice hBoundsD.
exists A; split; first by move=> j; exact: (hA j).1.
move=> r hr.
have hInvR : 0 < r^-1 by rewrite invr_gt0.
pose T (x : X) := r^-1*:x+0.
pose g x := phi (T x).
pose F j x := (r^-1)^+j*:D j (T x).
pose K' := (fun x : XT => r*:x+0) @` K.
have hSc : continuous (fun x : XT => r*:x+0).
  have h0 := @norm_everywhere_differentiable_class_zero R X X NX NX GX setT
    (fun x=>r*:x+0) _ (fun x (_ : True) => @norm_affine_dilation_differential R X NX GX r 0 x).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X X NX NX GX GX setT _ x h0 Logic.I).
have hComp : compact K' := continuous_compact (continuous_subspaceT hSc) hK.
have hPre : norm_class_all_orders GX GS setT g.
  exact: (@norm_class_infinity_affine_dilation R X R^o NX NS GX GS Z ev ZN hZ phi r^-1 0 hClass).
exists g,F,K'; split; first exact hPre.
split; first exact hComp.
split.
- move=> y hy.
  change (exists2 x : XT, K x & (r*:x+0)=y) in hy.
  move: hy=> [x hx hEq].
  rewrite -hEq.
  have hXK := hKU x hx.
  change (is_true (NX (x-0) < 1/2)) in hXK.
  rewrite subr0 in hXK.
  change (NX (r*:x+0) < r/2).
  rewrite addr0 inner_normZ (ger0_norm (ltW hr)) (ltr_pM2l hr).
  by rewrite mul1r in hXK.
split.
- move=> x hx.
  apply: hOff=> h.
  apply: hx.
  change (exists2 y : XT, K y & r*:y+0=x).
  exists (T x); first exact h.
  by rewrite /T !addr0 scalerA mulfV ?gt_eqF ?scale1r.
split; first by move=> x; exact: hBounds.
split.
- move=> x hx; apply: hOne.
  rewrite /T addr0 subr0 inner_normZ (ger0_norm (ltW hInvR)) mulrC ler_pdivrMr //.
  have e : (3/8:R)*r=3*r/8 by ring.
  by rewrite e.
move=> j x; split.
- exact: (@norm_higher_differential_affine_dilation R X R^o NX NS GX GS Z ev ZN hZ
  phi r^-1 0 j (D j) (fun y => (hD j).1 y Logic.I) x).
have hN := continuous_multilinear_norm_is_norm GS (hZ j).
have hInv : 0 <= (r^+j)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
rewrite /F (real_seminorm_scale hN.1) exprVn (ger0_norm hInv) mulrC.
exact (ler_wpM2r hInv ((hA j).2 (T x))).
Qed.
End AreaRegularityCutoff.
