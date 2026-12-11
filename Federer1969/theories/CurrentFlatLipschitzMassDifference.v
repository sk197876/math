(** Federer (1969), 4.1.28, p. 385:
    transfer the original source mass approximation
    through its Lipschitz chart with the sharp
    power (Lip f)^m from 4.1.14, p. 370.
    Flatness of the difference is derived from
    the original union laws; no normality is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces LipschitzUP SmoothCompactSet FlatCurrentsUP FlatCurrentUnion
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentMassSealed CurrentNormalLipschitzMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [current_flat_lipschitz_mass_difference_bound]:
    the exact original mass error after the
    Lipschitz image in 4.1.28, p. 385.
    The coefficient zero and degree zero cases
    are retained by the earlier sharp bound. *)
Theorem current_flat_lipschitz_mass_difference_bound
    (R : realType) (h2 : (1+1:R)!=0) d n m
    (Z : set (R_n R d)) (U : set (R_n R n))
    (hZ : forall x, Z x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R d)) Z x)
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (f : R_n R d -> R_n R n) (hImage : forall x, Z x -> U (f x))
    (hLocal : @is_locally_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) Z f)
    (T S : @current_space R h2 d Z hZ m)
    (hT : @is_flat_current R h2 d m Z hZ T)
    (hS : @is_flat_current R h2 d m Z hZ S) L
    (hBound : @is_metric_lipschitz_bound R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) Z f L) :
  (@CurrentMass.value R h2 d m Z hZ (T-S)< +oo)%E ->
  (@CurrentMass.value R h2 n m U hU
    (@CurrentFlatLipschitzPushforward.value R h2 d n m Z U hZ hU f hImage hLocal T hT-
      @CurrentFlatLipschitzPushforward.value R h2 d n m Z U hZ hU f hImage hLocal S hS)<=
    (L^+m)%:E*@CurrentMass.value R h2 d m Z hZ (T-S))%E.
Proof.
move=> hFinite.
have hDifference : @is_flat_current R h2 d m Z hZ (T-S).
  have h := @flat_current_linear_combination R h2 d m Z hZ (-1) S T hS hT.
  by rewrite scaleN1r addrC in h.
have [K hK] := hDifference.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 d n m Z U hZ hU
  f hImage hLocal (T-S) hDifference.
have hBoundK : @is_metric_lipschitz_bound R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (smooth_compact_carrier K) f L.
  split; first exact: hBound.1.
  move=> x y hx hy.
  exact: (@hBound.2 x y (smooth_compact_in_domain K x hx) (smooth_compact_in_domain K y hy)).
have h := @current_flat_lipschitz_image_mass_bound R h2 d n m Z U hZ hU
  f hImage hLocal K (T-S) Q L hK hFinite
  ((@CurrentFlatLipschitzPushforward.laws R h2 d n m Z U hZ hU
    f hImage hLocal (T-S) hDifference).2 K hK) hBoundK.
have hValue := @current_flat_lipschitz_pushforward_subtract R h2 d n m Z U hZ hU
  f hImage hLocal T S hT hS hDifference.
by rewrite /Q hValue in h.
Qed.
