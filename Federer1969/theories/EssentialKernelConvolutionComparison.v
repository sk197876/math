(** Federer (1969), 5.2.7, p. 542: a change of kernel is controlled
    by its scalar norm integral against the bounded input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations RealNormUP NormMetric
  NormBoundedBilinearUP EuclideanLebesgueDimensions PartialFunctionBasic
  MeasureVectorIntegralUP TotalVectorIntegralArithmetic TotalVectorIntegralEstimate
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelConvolutionComparison.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variable f : X -> U.
Variables (K L : X -> V) (g k : X -> W).

(** Source for [kernel_convolution_comparison]: Federer 5.2.7,
    p. 542, the norm estimate for the difference of convolution values.
    Restrict the bound to the reflected support of the input. This form
    applies both to translations and to smooth truncations of the kernel. *)
Theorem kernel_convolution_comparison (x:X) (M C a:R) (H:X->R) :
  bilinear B -> 0<=C -> (forall u v, NW (B u v)<=C*(NU u*NV v)) ->
  0<=M -> (forall u, NU (f u)<=M) ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_bilinear_kernel_convolution hNW B f L k ->
  (forall w, 0<=H w) -> (forall w, f (x-w)!=0 -> NV (K w-L w)<=H w) ->
  is_measure_integral mu (real_total_integrand H) a%:E ->
  NW (g x-k x)<=C*(M*a).
Proof.
move=>hB hC hPair hM hInput hG hK hH hDiff hIntegral.
pose F w := B (f (x-w)) (K w-L w).
have hDiffInt := @total_vector_integral_subtract R X W NW hNW mu hm
  (fun w=>B (f (x-w)) (K w)) (fun w=>B (f (x-w)) (L w)) (g x) (k x) (hG x) (hK x).
have hEq : (fun w:X=>B (f (x-w)) (K w)-B (f (x-w)) (L w))=F.
  apply: funext=>w.
  have hLinear := hB.2 (f (x-w)) (-1) (L w) (K w).
  rewrite !scaleN1r [(-L w)+_]addrC [(-B _ _)+_]addrC in hLinear.
  exact: esym hLinear.
rewrite hEq in hDiffInt.
have hScaled := @real_total_integral_scale R X mu hm H a (C*M) hIntegral.
rewrite mulrA.
apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm F (g x-k x)
  (fun w=>(C*M)*H w) ((C*M)*a) hDiffInt hScaled)=>w.
apply: le_trans (hPair (f (x-w)) (K w-L w)) _.
case: (eqVneq (f (x-w)) 0)=>[hZero|hNonzero].
- rewrite hZero (real_seminorm_zero hNU.1) mul0r mulr0.
  exact: mulr_ge0 (mulr_ge0 hC hM) (hH w).
- have hFirst := ler_wpM2r (real_seminorm_nonnegative hNV.1 (K w-L w)) (hInput (x-w)).
  have hNext := ler_wpM2l hM (hDiff w hNonzero).
  have hLast := ler_wpM2l hC (le_trans hFirst hNext).
  by rewrite [C*(M*H w)]mulrA in hLast.
Qed.
End KernelConvolutionComparison.
