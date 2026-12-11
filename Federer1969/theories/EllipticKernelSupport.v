(** Federer (1969), 5.2.3, p. 535: the translated square-root
    cutoff has compact support strictly inside the ball
    and the derivative scales by the reciprocal radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology ring.
From Federer Require Import Hom LinearGroupTopology RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness
  NormRegularity NormRegularityOperations NormAffineDilationDifferentials
  ContinuousMultilinearSealed NormDifferentialUP NormDifferentialLipschitzBound
  NormClassOneUP NormClassZeroTopology NormOpenDomainLaws NormBoundedLinearTopology
  CompactSupportFunctionUP
  EllipticKernelMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSupport.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun r : R^o => `|r|).
Local Notation T := (real_norm_metric_space GX).
Variable psi : X -> R^o.
Variable b : X.
Variable eps : R.
Hypothesis heps : 0 < eps.
Local Notation a := (Num.sqrt ((eps ^+ m)^-1)).
Local Notation phi := (fun x : X => elliptic_kernel_cutoff psi eps (x-b)).

(** Source for [elliptic_kernel_translate_smooth]: the
    cutoff in the definition of the localized test on
    p. 535 of Federer 5.2.3 is globally smooth. *)
Lemma elliptic_kernel_translate_smooth :
  norm_class_all_orders GX GR setT psi ->
  norm_class_all_orders GX GR setT phi.
Proof.
move=> hPsi.
pose Z := fun j => @ContinuousMultilinear.space R j X R^o NX NR GX GR.
pose ev := fun j => @ContinuousMultilinear.evaluation R j X R^o NX NR GX GR.
pose ZN := fun j => @ContinuousMultilinear.norm R j X R^o NX NR GX GR.
pose hZ := fun j => @ContinuousMultilinear.laws R j X R^o NX NR GX GR.
have hCompose := @norm_class_infinity_affine_dilation R X R^o NX NR GX GR
  Z ev ZN hZ psi eps^-1 (- (eps^-1 *: b)) hPsi.
move=> j.
have h := @norm_class_scale R X R^o NX NR GX GR setT
    (fun x => psi (eps^-1 *: x - eps^-1 *: b)) a j (hCompose j).
have hEq : (fun x : X => a * psi (eps^-1 *: x - eps^-1 *: b)) = phi.
  by apply: funext=> x; rewrite /elliptic_kernel_cutoff scalerBr.
by rewrite -hEq.
Qed.

(** Source for [elliptic_kernel_translate_lipschitz]: the
    amplitude and derivative scaling in the middle of
    Federer 5.2.3, p. 535. *)
Lemma elliptic_kernel_translate_lipschitz (L : R) :
  (forall x y, `|psi x - psi y| <= L * NX (x-y)) ->
  forall x y, `|phi x - phi y| <= a * L * eps^-1 * NX (x-y).
Proof.
move=> hLip x y.
have h0 := sqrtr_ge0 ((eps ^+ m)^-1).
have hInv : 0 <= eps^-1 by rewrite invr_ge0; exact: ltW heps.
rewrite /elliptic_kernel_cutoff -mulrBr normrM (ger0_norm h0).
have h := hLip (eps^-1 *: (x-b)) (eps^-1 *: (y-b)).
have hDiff : eps^-1 *: (x-b) - eps^-1 *: (y-b) = eps^-1 *: (x-y).
  rewrite -scalerBr.
  by rewrite opprB -addrA (addrA (-b) b (-y)) addNr add0r.
rewrite hDiff inner_normZ (ger0_norm hInv) in h.
have hScaled := ler_wpM2l h0 h.
have hEq : a * (L * (eps^-1 * NX (x-y))) = a * L * eps^-1 * NX (x-y) by ring.
by rewrite hEq in hScaled.
Qed.

(** Source for [elliptic_kernel_translate_differential_bound]:
    the reciprocal-radius derivative bound used on p. 535 of
    Federer 5.2.3, with the original Hom derivative. *)
Lemma elliptic_kernel_translate_differential_bound (L : R) (x : X)
    (D : Hom X R^o) :
  (forall x y, `|psi x - psi y| <= L * NX (x-y)) ->
  has_norm_differential NX NR setT phi x D ->
  forall v, `|D v| <= a * L * eps^-1 * NX v.
Proof.
move=> hLip hD.
exact: (@norm_differential_global_lipschitz_bound R X R^o NX NR GX GR
  phi x D (a * L * eps^-1) hD (elliptic_kernel_translate_lipschitz hLip)).
Qed.

(** Source for [elliptic_kernel_translate_support]: the
    localized test in Federer 5.2.3, p. 535, is supported
    in the epsilon-ball about its centre. *)
Lemma elliptic_kernel_translate_support :
  compact (@real_function_support R T psi) ->
  @real_function_support R T psi `<=` [set z | NX z < 1] ->
  compact (@real_function_support R T phi) /\
  @real_function_support R T phi `<=` [set x | NX (x-b) < eps].
Proof.
move=> hK hK1.
pose K := @real_function_support R T psi.
pose G (z : X) := b + eps *: z.
pose C := (fun z : T => (G z : T)) @` K.
have hCG : norm_class GX GX setT G 0%N.
  have hLinear : norm_bounded_linear NX NX (eps *: (@hom_identity R X)).
    exists eps; split; first exact: ltW heps.
    move=> x.
    by rewrite hom_scaleE hom_identityE inner_normZ (ger0_norm (ltW heps)).
  have hFull (x : X) (_ : setT x) := @norm_full_domain_interior R X NX x.
  have hClass := @norm_class_linear R X X NX NX GX GX setT
    (eps *: (@hom_identity R X)) 0%N hFull hLinear.
  have hConst := @norm_class_constant R X X NX NX GX GX setT b 0%N hFull.
  have hE : G = (fun z => b + (eps *: (@hom_identity R X)) z).
    by apply: funext=> z; rewrite hom_scaleE hom_identityE.
  rewrite hE; exact: norm_class_add hConst hClass.
have hG : continuous (fun z : T => (G z : T)).
  move=> z; exact: (@norm_class_zero_continuous_at R X X NX NX GX GX
    setT G z (norm_class_continuous hCG) Logic.I).
have hC : @compact T C := continuous_compact (continuous_subspaceT hG) hK.
have hClosed : @closed T C := compact_closed (@metric_hausdorff R T) hC.
have hepsN : eps != 0 by rewrite gt_eqF.
have hOff (x : T) : ~ C x -> phi x = 0.
  move=> hx.
  have hz : ~ K (eps^-1 *: (x-b)).
    move=> hz; apply: hx; exists (eps^-1 *: (x-b)); first exact: hz.
    by rewrite /G scalerA mulfV // scale1r addrC subrK.
  rewrite /elliptic_kernel_cutoff.
  by rewrite (@real_function_zero_off_support R T psi _ hz) mulr0.
split; first exact: real_function_compact_support_in_closed_set hC hClosed hOff.
move=> x hx.
have [z hz <-] := real_function_support_in_closed_set hClosed hOff hx.
change (is_true (NX (G z - b) < eps)).
rewrite /G (addrAC b (eps *: z) (- b)) subrr add0r
  inner_normZ (ger0_norm (ltW heps)).
have hSmall := @hK1 z hz.
have hProduct : eps * NX z < eps * 1 by rewrite (ltr_pM2l heps).
by rewrite mulr1 in hProduct.
Qed.
End KernelSupport.
