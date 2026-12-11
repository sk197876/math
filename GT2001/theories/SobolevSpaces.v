(** Gilbarg and Trudinger (2001), §7.5, pp. 153–154.
    Finite-exponent Sobolev membership and the closure that defines
    zero boundary values. The derivative representatives are explicit
    so that membership does not select arbitrary values on null sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP SymmetricMultiIndices
  Distributions MeasureRestriction TotalScalarLpUP ExtendedPositivePower.
From GT2001 Require Import WeakDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSpaces.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation mu := (measure_restrict (@euclidean_lebesgue_measure R n) (U : set T)).

(** Source for [sobolev_derivatives]: the multiindices with orders
    at most k in §7.5, p. 153. The order zero entry represents u. *)
Definition sobolev_derivatives k := forall i : 'I_k.+1, symmetric_indices n i -> X -> R.

(** Source for [is_sobolev_derivative_family]: membership in W^{k,p}
    in §7.5, p. 153, with the weak derivatives kept as witnesses. *)
Definition is_sobolev_derivative_family k (p : R) (u : X -> R)
    (D : sobolev_derivatives k) :=
  total_scalar_lp mu p%:E u /\
  forall (i : 'I_k.+1) (a : symmetric_indices n i),
    has_weak_derivative hU a u (D i a) /\ total_scalar_lp mu p%:E (D i a).

(** Source for [in_sobolev_space]: the space W^{k,p}(U) in §7.5,
    p. 153. All component conditions use the same domain and exponent. *)
Definition in_sobolev_space k (p : R) (u : X -> R) :=
  exists D : sobolev_derivatives k, is_sobolev_derivative_family p u D.

(** Source for [sobolev_norm]: equation (7.22), p. 153. The finite
    sum of integrals of the pth powers is written as the sum of the
    pth powers of the component Lebesgue norms. *)
Definition sobolev_norm k (p : R) (D : sobolev_derivatives k) : \bar R :=
  extended_positive_power
    (\sum_(i < k.+1) \sum_(a : symmetric_indices n i)
      extended_positive_power (total_scalar_lp_norm mu p%:E (D i a)) p)%E p^-1.

(** Source for [in_zero_trace_sobolev_space]: the definition of
    W^{k,p}_0(U) as the closure of compactly supported smooth tests
    in §7.5, p. 154. The approximation uses the norm of (7.22). *)
Definition in_zero_trace_sobolev_space k (p : R) (u : X -> R) :=
  exists D : sobolev_derivatives k,
    is_sobolev_derivative_family p u D /\
    forall eps : R, 0 < eps -> exists (phi : DT) (Dphi : sobolev_derivatives k),
      is_sobolev_derivative_family p (test phi) Dphi /\
      (sobolev_norm p (fun i a x => D i a x - Dphi i a x)%R < eps%:E)%E.

(** Source for [zero_trace_sobolev_inclusion]: the closure defining
    W^{k,p}_0(U) is taken in W^{k,p}(U), §7.5, p. 154. *)
Lemma zero_trace_sobolev_inclusion k (p : R) (u : X -> R) :
  in_zero_trace_sobolev_space k p u -> in_sobolev_space k p u.
Proof. by move=> [D [hD _]]; exists D. Qed.

End SobolevSpaces.
