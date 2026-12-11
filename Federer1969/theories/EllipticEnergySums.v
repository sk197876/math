(** Federer (1969), 5.2.11, p. 549: bookkeeping for the integrals in the
    proof of the property of Omega * DE. We prove that the energy
    B(eta, zeta) = int A[eta(x), zeta(x)] dL^m x of a constant symmetric
    form is unique (2.4.2, p. 81) and additive in its first argument
    over finite sums (2.4.4, p. 83), and that the L^2 pairing of
    5.2.1, p. 532, of two Hom(R^m, R^k)-valued functions is the sum of
    the integrals of the coordinate pairings
      (Omega, Z) = sum_i int Omega(x)(e_i) . Z(x)(e_i) dL^m x,
    by the formula Q(f, g) = sum_i f(e_i) . g(e_i) for the inner product
    of 1.7.9, p. 35, computed in an orthonormal basis. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  OrthonormalFamilies EuclideanHomInnerCharts HomInner HomInnerCoordinates
  EuclideanLebesgueDimensions SymmetricForms CurrentMapDifferential
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureDensityNullSets MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic RealSubsetIntegralGraph EllipticL2
  EllipticPairingGraphs EllipticSystemForms EllipticSymbolOperator
  EllipticIntegrationByParts EllipticEnergyTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_zero_total_integral]: Federer 2.4.2, p. 81:
    the integral of the zero function is 0, used in 5.2.11, p. 549. *)
Lemma elliptic_zero_total_integral (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) :
  is_measure_integral mu (real_total_integrand (fun _ : X => (0 : R)))
    0%:E.
Proof.
apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral
  hm))=> x y.
by rewrite real_total_integrand_graph.
Qed.

Section EnergySums.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation Ht := (fun g : X -> H =>
  partial_function_total (fun x : T => (g x : TH))).

(** Source for [elliptic_energy_total]: Federer 5.2.3, p. 534: on
    U = R^m the energy is the integral over R^m. *)
Lemma elliptic_energy_total (A : S_m H R^o 2) (eta zeta : X -> H) b :
  is_elliptic_energy setT (fun _ => A) eta zeta b <->
  is_measure_integral mu (real_total_integrand
    (fun x => elliptic_form_value A (eta x) (zeta x))) b%:E.
Proof.
exact: (@real_subset_integral_total R T mu setT _ _ b%:E
  (fun _ _ => erefl) (fun x hx => False_ind _ (hx Logic.I))).
Qed.

Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation ha := (elliptic_form_symmetric_bilinear A).

(** Source for [elliptic_energy_unique]: Federer 2.4.2, p. 81, the
    integral B(eta, zeta) of 5.2.3, p. 534, is unique; used in 5.2.11,
    p. 549. *)
Lemma elliptic_energy_unique (eta zeta : X -> H) (b b' : R) :
  is_elliptic_energy setT (fun _ => A) eta zeta b ->
  is_elliptic_energy setT (fun _ => A) eta zeta b' -> b = b'.
Proof.
move=> hb hb'.
have := measure_integral_unique hb hb'.
by case.
Qed.

(** Source for [elliptic_energy_big]: Federer 2.4.4, p. 83: the energy
    B(eta, zeta) of 5.2.3, p. 534, is additive over finite sums in its
    first argument; used in 5.2.11, p. 549. *)
Lemma elliptic_energy_big (I : Type) (s : seq I) (eta : I -> X -> H)
    (zeta : X -> H) (b : I -> R) :
  (forall i, is_elliptic_energy setT (fun _ => A) (eta i) zeta (b i)) ->
  is_elliptic_energy setT (fun _ => A) (fun x => \sum_(i <- s) eta i x)
    zeta (\sum_(i <- s) b i).
Proof.
move=> hb; apply/elliptic_energy_total.
have hSum := real_total_integral_big hm s (elliptic_zero_total_integral hm)
  (fun i => (elliptic_energy_total A (eta i) zeta (b i)).1 (hb i)).
move: hSum; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> x; rewrite (bilinear_suml ha.1).
Qed.

(** Source for [elliptic_pairing_coordinates]: Federer 5.2.1, p. 532,
    and 1.7.9, p. 35: the L^2 pairing (Omega, Z) of Hom(R^m, R^k)-valued
    functions is sum_i int Omega(x)(e_i) . Z(x)(e_i) dL^m x; used in
    5.2.11, p. 549. *)
Lemma elliptic_pairing_coordinates (Om Z : X -> H) (c : 'I_m -> R) :
  (forall i, is_measure_integral mu
    (real_total_integrand (fun x => dotY (Om x (e i)) (Z x (e i))))
    (c i)%:E) ->
  elliptic_l2_pairing mu Q (Ht Om) (Ht Z) (\sum_(i < m) c i)%:E.
Proof.
move=> hc.
apply/(@elliptic_total_pairing_integral_iff R T H Q mu Om Z).
have hSum := real_total_integral_big hm (index_enum 'I_m)
  (elliptic_zero_total_integral hm) hc.
move: hSum; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x.
have ho : orthonormal_family dotX e.
  by move=> i j; rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
rewrite /euclidean_hom_inner_product.
by rewrite (hom_inner_orthonormal_sum hX hY (@coordinate_basisP R m)
  (@coordinate_basisP R m) ho).
Qed.
End EnergySums.
