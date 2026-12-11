(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.11).
    The cutoff-gradient contribution in (10.8) is bounded by the
    derivative bound of the cutoff times the square moment of the
    tangential difference quotient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness NormHigherCurveDerivativeUP
  EllipticCutoffDifferential MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  RadialHolderExtensionPolar.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCutoffMoment.
Variables (R : realType) (m k : nat) (T : choiceType).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Variable J : T -> Hom X R^o.
Variable L : R.
Hypotheses (hL : 0 <= L) (hJ : forall x q, `|J x q| <= L*NX q).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Z v := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).

Theorem giusti_10_1_cutoff_rank_one_moment (v : T -> Y) a :
  is_measure_measurable_function mu (real_total_integrand (fun x => (NH (Z v x))^+2)) ->
  I (fun x => (NY (v x))^+2) a ->
  exists b, I (fun x => (NH (Z v x))^+2) b /\ 0 <= b <= L^+2*a.
Proof.
move=> hMeas hA.
have hMajor := @real_total_integral_scale R T mu hm _ a (L^+2) hA.
have hDom x : `|(NH (Z v x))^+2| <= L^+2*(NY (v x))^+2.
  rewrite (ger0_norm (sqr_ge0 _)) -exprMn.
  have h := @elliptic_cutoff_rank_one_bound R m k (J x) (v x) L hL (hJ x).
  by rewrite (ler_sqr (inner_norm_nonnegative hH _) (mulr_ge0 hL (inner_norm_nonnegative hY _))).
have [b [hb hB]] := @real_total_dominated_integral R T mu hm _ _ _ hMeas hMajor hDom.
have h0 := @total_integral_nonnegative R T mu (fun x => (NH (Z v x))^+2) b%:E hm
  (fun x => sqr_ge0 _) hb.
rewrite lee_fin in h0.
exists b; split=> //; apply/andP; split=> //.
by rewrite (ger0_norm h0) in hB.
Qed.
End BoundaryCutoffMoment.
