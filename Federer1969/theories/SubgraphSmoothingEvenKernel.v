(** Federer (1969), 4.5.9, p. 488. The convolution proof uses a
    smoothing kernel invariant under reflection. Averaging a kernel
    of 4.1.2 with its reflection gives the required kernel. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness RealNormUP NormMetric InnerNorm NormRegularity
  NormRegularityOperations CompactSupportFunctionUP EuclideanLebesgueDimensions
  MeasureIntegralUP SummableRealArithmetic SmoothingKernelUP
  SmoothingKernelSealed SmoothingKernelReflection SmoothingDilationUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingEvenKernel.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation reflected := (fun x : X => phi (-x)).

(** Source for [subgraph_smoothing_even_kernel]: the smoothing kernel
    chosen in Federer 4.5.9, p. 488, satisfies Phi(-z) = Phi(z).
    Definition by averaging the kernel of 4.1.2 with its reflection. *)
Definition subgraph_smoothing_even_kernel (x : X) : R :=
  (2 : R)^-1 * (phi x + reflected x).

(** Source for [subgraph_smoothing_kernel_even]: the reflection
    identity required of Phi in Federer 4.5.9, p. 488. *)
Lemma subgraph_smoothing_kernel_even x :
  subgraph_smoothing_even_kernel (-x) = subgraph_smoothing_even_kernel x.
Proof. by rewrite /subgraph_smoothing_even_kernel opprK addrC. Qed.

(** Source for [subgraph_smoothing_even_kernel_laws]: the averaged
    Phi has the smoothness, nonnegativity, support and normalization
    of Federer 4.1.2, p. 346, as used in 4.5.9, p. 488.
    Supporting lemma. *)
Lemma subgraph_smoothing_even_kernel_laws :
  is_smoothing_kernel subgraph_smoothing_even_kernel.
Proof.
have hPhi := SmoothingKernel.laws R n.
have hRef := smoothing_reflected_kernel_laws hPhi.
pose A := @real_function_support R XT phi.
pose B := @real_function_support R XT reflected.
pose C := A `|` B.
have hC : compact C := compactU (smoothing_kernel_support_compact hPhi)
  (smoothing_kernel_support_compact hRef).
have hClosed : closed C := compact_closed (@metric_hausdorff R XT) hC.
have hSupport : @real_function_support R XT subgraph_smoothing_even_kernel
    `<=` C.
  apply: real_function_support_in_closed_set hClosed _ => x hx.
  have hA : ~ A x by move=> h; apply: hx; left.
  have hB : ~ B x by move=> h; apply: hx; right.
  by rewrite /subgraph_smoothing_even_kernel
    (real_function_zero_off_support hA) (real_function_zero_off_support hB)
    addr0 mulr0.
constructor.
- move=> k.
  change (norm_class hNX (@scalar_absolute_value_norm R) setT
    (fun x : X => (2 : R)^-1 *: (phi x + reflected x : R^o)) k).
  apply: norm_class_scale.
  exact: (norm_class_add (smoothing_kernel_smooth hPhi k)
    (smoothing_kernel_smooth hRef k)).
- move=> x; rewrite /subgraph_smoothing_even_kernel.
  apply: mulr_ge0; first by rewrite invr_ge0 ler0n.
  exact: (addr_ge0 (smoothing_kernel_nonnegative hPhi x)
    (smoothing_kernel_nonnegative hRef x)).
- exact: (@subclosed_compact XT
    (@real_function_support R XT subgraph_smoothing_even_kernel) C
    (@real_function_support_closed R XT subgraph_smoothing_even_kernel)
    hC hSupport).
- move=> x /hSupport [hx|hx].
  exact: (smoothing_kernel_support_unit_ball hPhi hx).
  exact: (smoothing_kernel_support_unit_ball hRef hx).
- have hm := euclidean_lebesgue_is_measure R n.
  have hSum := real_total_integral_add hm (smoothing_kernel_integral_one hPhi)
    (smoothing_kernel_integral_one hRef).
  have hScale := real_total_integral_scale hm ((2 : R)^-1) hSum.
  have hOne : (2 : R)^-1 * (1 + 1) = 1.
    change ((2 : R)^-1 * 2 = 1).
    by rewrite mulVf ?pnatr_eq0.
  by rewrite hOne in hScale.
Qed.

(** Source for [subgraph_smoothing_dilation_even]: the regularization
    of Federer 4.5.9, p. 488, uses the reflected dilation Phi_e(-z).
    The positive-scale formula of 4.1.2 preserves kernel symmetry.
    Supporting lemma. *)
Lemma subgraph_smoothing_dilation_even (family : R -> X -> R) :
  is_smoothing_dilation subgraph_smoothing_even_kernel family ->
  forall e, 0 < e -> forall x, family e (-x) = family e x.
Proof.
move=> hFamily e he x.
by rewrite !hFamily // scalerN subgraph_smoothing_kernel_even.
Qed.

End SubgraphSmoothingEvenKernel.
