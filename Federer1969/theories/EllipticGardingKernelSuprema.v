(** Federer (1969), 5.2.3, pp. 534–535: the number N in
    the Gårding estimate is the maximum of the two exact
    suprema for the kernel square root and its differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness NormMetric RealNormUP InnerConvex NormRegularity
  NormClassOneUP NormDifferentialUP NormDifferentialConvexBound
  NormOperatorNormUP NormOperatorNormSealed UniformFunctionNormUP BoundedFunctionNormSealed
  EuclideanLebesgueDimensions CompactSupportFunctionUP SmoothingKernelUP
  MeasureIntegralUniqueness SummableRealFunctionUP LatticeL1ApproximationLaws
  EllipticGardingKernelBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSuprema.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GX).

(** Source for [elliptic_garding_kernel_suprema_exists]:
    N is exactly the number before the first displayed inequality
    in Federer 5.2.3, pp. 534–535. The increment estimate with
    this least bound follows from 3.1.1, pp. 210–211. *)
Theorem elliptic_garding_kernel_suprema_exists :
  exists (psi : X -> R^o) (D : X -> Hom X R^o) (op : X -> R) (N0 N1 : R),
    (forall x, 0<=psi x) /\
    norm_class_all_orders GX GS setT psi /\
    @compact T (@real_function_support R T psi) /\
    @real_function_support R T psi `<=` [set x | NX x<1] /\
    is_smoothing_kernel (fun x => psi x^+2) /\
    (forall x, has_norm_differential NX NS setT psi x (D x) /\
      is_norm_operator_norm NX NS (D x) (op x)) /\
    is_uniform_function_norm psi N0 /\ is_uniform_function_norm op N1 /\
    let N := Order.max N0 N1 in
    0<N /\ (forall x, `|psi x|<=N) /\
    forall x y, `|psi x-psi y|<=N*NX (x-y).
Proof.
have [psi [C [hP0 [hP [hK [hSupp [hMass [hC [hAmp [_ hDer]]]]]]]]]] :=
  @elliptic_garding_kernel_and_bounds_exists R m.
have [D hD] := (@norm_class_firstP R X R^o NX NS GX GS setT psi).1 (hP 1%N).
have hD0 x := @norm_class_one_differential R X R^o NX NS setT psi D hD x Logic.I.
have hBoundD x := norm_differential_bounded (hD0 x).
pose op x := @NormOperatorNorm.value R X R^o NX NS GX GS (D x) (hBoundD x).
have hOp x : is_norm_operator_norm NX NS (D x) (op x) :=
  @NormOperatorNorm.laws R X R^o NX NS GX GS (D x) (hBoundD x).
have hOpBound x : `|op x|<=C.
  rewrite (ger0_norm (norm_operator_nonnegative (hOp x))).
  exact: (norm_operator_least (hOp x) (ltW hC) (hDer x (D x) (hD0 x))).
have hF0 : exists M : R, 0<=M /\ forall x, `|psi x|<=M by exists C; split; [exact: ltW hC|exact: hAmp].
have hF1 : exists M : R, 0<=M /\ forall x, `|op x|<=M by exists C; split; [exact: ltW hC|exact: hOpBound].
pose N0 := @BoundedFunctionNorm.value R X psi hF0.
pose N1 := @BoundedFunctionNorm.value R X op hF1.
have hN0 : is_uniform_function_norm psi N0 := @BoundedFunctionNorm.laws R X psi hF0.
have hN1 : is_uniform_function_norm op N1 := @BoundedFunctionNorm.laws R X op hF1.
have hN0Pos : 0<N0.
  case: (eqVneq N0 0)=> hZ; last by rewrite lt_neqAle eq_sym hZ (uniform_function_norm_nonnegative hN0).
  have hZero x : psi x=0.
    have h := uniform_function_norm_bound hN0 x.
    by move: h; rewrite hZ normr_le0=> /eqP.
  have h0 : (fun x => psi x^+2) = (fun _ => (0:R)).
    by apply: funext=> x; rewrite hZero expr0n.
  have hI := smoothing_kernel_integral_one hMass.
  rewrite h0 in hI.
  have hi := real_total_zero_integral (euclidean_lebesgue_is_measure R m).
  have hE := EFin_inj (measure_integral_unique hI hi).
  by move: (@oner_neq0 R); rewrite hE eqxx.
exists psi,D,op,N0,N1; split=> //; split=> //; split=> //; split=> //; split=> //.
split; first by move=> x; split; [exact: hD0|exact: hOp].
split=> //; split=> //.
pose N := Order.max N0 N1.
have hNN : 0<N by rewrite /N lt_max hN0Pos.
have hN0N : N0<=N by rewrite /N le_max lexx.
have hN1N : N1<=N by rewrite /N le_max lexx orbT.
split=> //; split.
- move=> x; exact: le_trans (uniform_function_norm_bound hN0 x) hN0N.
have hConv : @is_inner_convex R X setT by move=> x y _ _ a _ _.
have hDist := @norm_differential_convex_bound R X R^o NX NS GX GS
  setT setT psi N hConv (ltW hNN).
have hAll x : setT x -> exists L : Hom X R^o,
    has_norm_differential NX NS setT psi x L /\ forall v, `|L v|<=N*NX v.
  move=> _; exists (D x); split; first exact: hD0.
  move=> v.
  have h := uniform_function_norm_bound hN1 x.
  rewrite (ger0_norm (norm_operator_nonnegative (hOp x))) in h.
  have hUpper : op x<=N := le_trans h hN1N.
  have hMul : op x * NX v<=N * NX v := ler_wpM2r (inner_norm_nonnegative hX v) hUpper.
  exact (le_trans (norm_operator_bound (hOp x) v) hMul).
move=> x y; exact: (hDist hAll x y Logic.I Logic.I).
Qed.
End KernelSuprema.
