(** MK2, proof of Lemma 9.12. Sum the scalar squared
    estimates of Gilbarg and Trudinger (7.44) in orthonormal
    target coordinates to obtain the vector estimate with the
    same constant and the Hilbert norm of the derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates OrthonormalFamilies EuclideanLinearMaps InnerNorm EuclideanHomInnerCharts
  EuclideanStiefelInnerSplitting HomInnerCoordinates MeasureUP MeasureIntegralUP
  MeasureFiniteRealSumIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionVectorEnergy.
Variables (R : realType) (X : choiceType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation e := (@coordinate_basis R k).
Variables (mu : set X -> \bar R) (u : X -> E l) (D : X -> Hom (E k) (E l)).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_9_12_vector_energy_coordinates (a : 'I_l -> R) :
  is_measure mu -> (forall j, 0 <= a j) ->
  (forall j, int (fun x => (u x j)^+2) (a j)) ->
  int (fun x => (N l (u x))^+2) (\sum_j a j).
Proof.
move=> is_mu positive integrals.
have nonnegative j : (0 <= (a j)%:E)%E by rewrite lee_fin.
have component_sum := @measure_finite_real_sum_integral R X 'I_l mu is_mu (index_enum 'I_l)
  (fun j x => (u x j)^+2) (fun j => (a j)%:E) (fun j _ => nonnegative j)
  (fun j _ => integrals j).
have equality : (fun x => (N l (u x))^+2) = (fun x => \sum_j (u x j)^+2).
  by apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product; apply: eq_bigr=> j _; rewrite expr2.
by rewrite equality -sumEFin.
Qed.

Lemma mk2_9_12_hilbert_derivative_square (x : X) :
  (NH (D x))^+2 = \sum_j \sum_i ((D x (e i)) j)^+2.
Proof.
rewrite inner_norm_sqr /euclidean_hom_inner_product.
rewrite (hom_inner_orthonormal_sum _ _ (@coordinate_basisP R k) (@coordinate_basisP R k)
  (@euclidean_coordinate_orthonormal_family R k)).
rewrite exchange_big; apply: eq_bigr=> i _.
by rewrite /euclidean_inner_product; apply: eq_bigr=> j _; rewrite expr2.
Qed.

Theorem mk2_9_12_vector_poincare_from_coordinates (a : 'I_l -> R) (b : 'I_l -> 'I_k -> R) (r : R) :
  is_measure mu -> (forall j, 0 <= a j) -> (forall j i, 0 <= b j i) ->
  (forall j, int (fun x => (u x j)^+2) (a j)) ->
  (forall j i, int (fun x => ((D x (e i)) j)^+2) (b j i)) ->
  (forall j, a j <= (2*r)^+2 * \sum_i b j i) ->
  exists v w : R, [ /\ int (fun x => (N l (u x))^+2) v,
    int (fun x => (NH (D x))^+2) w & v <= (2*r)^+2*w ].
Proof.
move=> is_mu a0 b0 value_integrals differential_integrals bounds.
exists (\sum_j a j), (\sum_j \sum_i b j i); split.
- exact: mk2_9_12_vector_energy_coordinates is_mu a0 value_integrals.
- have each j : int (fun x => \sum_i ((D x (e i)) j)^+2) (\sum_i b j i).
    have nonnegative i : (0 <= (b j i)%:E)%E by rewrite lee_fin.
    have sum := @measure_finite_real_sum_integral R X 'I_k mu is_mu (index_enum 'I_k)
      (fun i x => ((D x (e i)) j)^+2) (fun i => (b j i)%:E)
      (fun i _ => nonnegative i) (fun i _ => differential_integrals j i).
    by rewrite -sumEFin.
  have nonnegative j : (0 <= (\sum_i b j i)%:E)%E by rewrite lee_fin sumr_ge0.
  have sum := @measure_finite_real_sum_integral R X 'I_l mu is_mu (index_enum 'I_l)
    (fun j x => \sum_i ((D x (e i)) j)^+2) (fun j => (\sum_i b j i)%:E)
    (fun j _ => nonnegative j) (fun j _ => each j).
  have equality : (fun x => (NH (D x))^+2) = (fun x => \sum_j \sum_i ((D x (e i)) j)^+2).
    exact: funext mk2_9_12_hilbert_derivative_square.
  by rewrite equality -sumEFin.
- rewrite mulr_sumr; exact: ler_sum (fun j _ => bounds j).
Qed.

End DecaySolutionVectorEnergy.
