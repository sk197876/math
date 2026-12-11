(** Federer (1969), 5.2.3, pp. 534–535: the smooth
    square-root cutoff has finite value and derivative
    bounds, so the localization constants are available. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness NormRegularity
  NormClassOneUP NormDifferentialUP NormDifferentialLipschitzBound
  NormCompactFunctionBound NormLocalLipschitzScalarProduct
  EuclideanLocalLipschitzCompactSupport CompactSupportFunctionUP
  SmoothingKernelUP EllipticSquareRootKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_garding_kernel_and_bounds_exists]:
    the kernel choice preceding Gårding's inequality in
    Federer 5.2.3, pp. 534–535. The finite common bound
    bounds both the values and the differential of its
    nonnegative square root. *)
Theorem elliptic_garding_kernel_and_bounds_exists (R : realType) m :
  let h := @euclidean_inner_productP R m in
  let N := inner_norm h in
  let hN := inner_norm_real_norm h in
  let T := real_norm_metric_space hN in
  exists (psi : R_n R m -> R^o) (C : R),
    (forall x, 0<=psi x) /\
    norm_class_all_orders hN (@scalar_absolute_value_norm R) setT psi /\
    @compact T (@real_function_support R T psi) /\
    @real_function_support R T psi `<=` [set x | N x < 1] /\
    is_smoothing_kernel (fun x => psi x^+2) /\
    0<C /\ (forall x, `|psi x|<=C) /\
    (forall x y, `|psi x-psi y|<=C*N (x-y)) /\
    forall (x : R_n R m) (D : Hom (R_n R m) R^o),
      has_norm_differential N (fun z : R^o=>`|z|) setT psi x D ->
      forall v, `|D v|<=C*N v.
Proof.
move=> h N hN T.
pose X := R_n R m.
pose NR (z : R^o) := `|z|.
pose GR := @scalar_absolute_value_norm R.
have [psi [hP0 [hP [hK [hSupp hMass]]]]]:= @elliptic_square_root_kernel_exists R m.
pose K := @real_function_support R T psi.
have hOff x : ~K x -> psi x=0 := @real_function_zero_off_support R T psi x.
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X R^o N NR hN GR
  setT K psi hK (fun _ _=>Logic.I) (norm_class_continuous (hP 0%N)).
have hClass := (@norm_class_firstP R X R^o N NR hN GR setT psi).1 (hP 1%N).
have hLocal := @norm_class_one_locally_metric_lipschitz R X R^o N NR hN GR
  setT psi hClass.
have [L [hL hLipschitz]] := @euclidean_local_lipschitz_compact_support_global R m R^o NR GR
  psi K hK hOff hLocal.
pose C := Order.max M L.
have hC : 0<C by rewrite /C lt_max hM.
have hML : M<=C by rewrite /C le_max lexx.
have hLL : L<=C by rewrite /C le_max lexx orbT.
have hCVal x : `|psi x|<=C.
  case: (pselect (K x))=> hx.
  - exact: le_trans (hBound x hx) hML.
  - rewrite (hOff x hx) normr0; exact: ltW hC.
have hCLip x y : `|psi x-psi y|<=C*N (x-y).
  exact: le_trans (hLipschitz x y) (ler_wpM2r (inner_norm_nonnegative h (x-y)) hLL).
exists psi,C; split=> //; split=> //; split=> //; split=> //; split=> //;
  split=> //; split=> //; split=> //.
move=> x D hD.
exact: (@norm_differential_global_lipschitz_bound R X R^o N NR hN GR psi x D C hD hCLip).
Qed.
