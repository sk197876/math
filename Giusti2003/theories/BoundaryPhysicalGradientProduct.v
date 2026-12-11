(** Giusti (2003), section 8.5 and Theorem 10.3. Apply the
    weak product rule to the coefficients of the inverse chart
    differential and sum the resulting scalar derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLipschitzProduct SobolevWeakFiniteSum.
From Giusti2003 Require Import BoundaryRestrictedSquareMajorant.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPhysicalGradientProduct.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu setT=mass%:E).
Variable i : 'I_m.
Local Notation Weak := (@has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i)).
Variables (J : finType) (a u w : J -> X -> R).
Variables (B C : R).
Hypotheses (hB : 0 <= B) (hC : 0 <= C).
Hypotheses (hAb : forall j x, U x -> Num.norm (a j x) <= B)
  (hAl : forall j x y, U x -> U y -> Num.norm (a j x-a j y) <= C*NX (x-y)).

Theorem giusti_10_3_physical_gradient_product_sum (s t : J -> R) :
  (forall j, L (u j) /\ L (w j) /\ Weak (u j) (w j)) ->
  (forall j, I (fun x => (w j x)^+2) (s j) /\ I (fun x => (u j x)^+2) (t j)) ->
  exists v : X -> R, L v /\ Weak (fun x => \sum_j a j x*u j x) v /\
    exists b, I (fun x => (v x)^+2) b /\
      0 <= b <= 2*(#|J|%:R)*(B^+2*(\sum_j s j)+C^+2*(\sum_j t j)).
Proof.
move=> hW hE.
have hp : (1:R) < 2 by rewrite ltr1n.
pose f j x := a j x*u j x.
have hPart j : exists g : X -> R,
    L (f j) /\ L g /\ Weak (f j) g /\
    exists b, I (fun x => (g x)^+2) b /\ 0 <= b <= 2*(B^+2*s j+C^+2*t j).
  have [d [_ [hd [_ hRule]]]] :=
    @gt_7_18_weak_lipschitz_coefficient_product R m U hU hUM i (a j) B C hB hC (@hAb j) (@hAl j).
  have [hu [hw hWeak]] := hW j.
  have [hF [hG hDer]] := @hRule 2 mass (u j) (w j) hp hm0 hmE hu hw hWeak.
  exists (fun x => a j x*w j x+d x*u j x); split=> //; split=> //; split=> //.
  exact: (@giusti_10_3_product_derivative_square R E Leb hLeb U (a j) d (u j) (w j)
    B C (s j) (t j) hB hC (fun x hx => conj (@hAb j x hx) (hd x)) hG (hE j).1 (hE j).2).
have [g hg] := choice hPart.
have [r hr] := choice (fun j => (hg j).2.2.2).
have [_ [hLp hWeak]] := @gt_7_3_finite_weak_sum R m U hU 2 mass hp hm0 hmE i J f g
  (fun j => conj (hg j).1 (conj (hg j).2.1 (hg j).2.2.1)).
exists (fun x => \sum_j g j x); split=> //; split=> //.
have [b [hb hBnd]] := @giusti_10_3_weak_sum_square_moment R E Leb hLeb U J g r hLp
  (fun j => (hr j).1).
exists b; split=> //.
have /andP[hb0 hbB] := hBnd.
rewrite hb0; apply: le_trans hbB _.
have eS : (\sum_j 2*(B^+2*s j+C^+2*t j)) = 2*(B^+2*(\sum_j s j)+C^+2*(\sum_j t j)).
  by rewrite [B^+2*_]big_distrr [C^+2*_]big_distrr /= -big_split /= big_distrr.
have e : 2*(#|J|%:R)*(B^+2*(\sum_j s j)+C^+2*(\sum_j t j)) =
    (#|J|%:R)*(\sum_j 2*(B^+2*s j+C^+2*t j)) by rewrite eS; ring.
rewrite e.
apply: ler_wpM2l; first exact: ler0n.
by apply: ler_sum=> j _; exact: (andP (hr j).2).2.
Qed.
End BoundaryPhysicalGradientProduct.
