(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    For each scalar slot, integration of the coordinate derivatives
    determines the whole integrated differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  FiniteCoordinates EuclideanScalarCoordinateMaps CoefficientCoordinates Hom Bilinear
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormClassOneUP NormFiniteLinearBound EuclideanCoordinateMetric
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic EllipticFiniteTestIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAverageCoordinates.
Variables (R : realType) (m : nat) (T : choiceType).
Local Notation X := (R_n R m).
Local Notation e := (@coordinate_basis R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NS := (fun z : R^o => `|z|).
Variables (mu : set T -> \bar R) (L : T -> Hom X R^o).
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_10_5_average_of_coordinate_differentials (a : 'I_m -> R) :
  is_measure mu -> (forall i, integral (fun t => L t (e i)) (a i)) ->
  exists D : Hom X R^o,
    norm_bounded_linear NX NS D /\
    (forall i, D (e i)=a i) /\
    forall h, integral (fun t => L t h) (D h).
Proof.
move=> measure_mu coordinate_integrals.
pose D := \sum_(i < m) a i *: (@euclidean_scalar_coordinate_map R m i).
have expand h : D h = \sum_(i < m) h i*a i.
  rewrite /D hom_sum_coefficientsE; apply: eq_bigr=> i _.
  rewrite hom_scaleE.
  change (a i*h i = h i*a i).
  exact: mulrC.
have linear_expand t h : L t h = \sum_(i < m) h i*L t (e i).
  rewrite -{1}(euclidean_coordinate_expansion h) -hom_as_linearE linear_sum.
  apply: eq_bigr=> i _.
  by rewrite linearZ hom_as_linearE.
exists D; split.
- exact: (@norm_finite_linear_bounded R X R^o _ _
    (inner_norm_real_norm (@euclidean_inner_productP R m)) (@scalar_absolute_value_norm R)
    m e (@coordinate_basisP R m) D).
split.
- move=> i; rewrite expand (bigD1 i) //= /coordinate_basis ffunE eqxx mul1r.
  rewrite big1 ?addr0 // => j ji.
  by rewrite ffunE (negbTE ji) mul0r.
move=> h; rewrite expand.
have add := @elliptic_finite_test_integrals_sum R T mu measure_mu 'I_m
  (fun i t => h i*L t (e i)) (fun i => h i*a i)
  (fun i => @real_total_integral_scale R T mu measure_mu _ _ (h i) (coordinate_integrals i)).
apply: (measure_integral_graph_equivalent _ add)=> t z.
by rewrite !real_total_integrand_graph linear_expand.
Qed.


Lemma mk2_10_5_averaged_coordinate_field_continuity (U : set X) (D : X -> Hom X R^o) :
  (forall i, norm_class_zero NX NS U (fun x => D x (e i))) ->
  norm_field_continuous NX NS U D.
Proof.
move=> coordinate_class x Ux eps eps0.
pose c := eps/(m.+1%:R).
have d0 : 0 < (m.+1%:R : R) by rewrite ltr0n.
have c0 : 0 < c := divr_gt0 eps0 d0.
pose P i r := forall h, U (x+h) -> NX h < r -> `|D (x+h) (e i)-D x (e i)| < c.
have one i : exists r, 0 < r /\ P i r := (coordinate_class i x Ux).2 c c0.
have common (indices : seq 'I_m) : exists r, 0 < r /\ forall i, i \in indices -> P i r.
  elim: indices=> [|i indices [d [hd near_tail]]].
    by exists 1; split; first exact: ltr01.
  have [r [hr near_head]] := one i.
  exists (Num.min r d); split; first by rewrite lt_min hr hd.
  move=> j; rewrite in_cons=> /orP[/eqP ->|in_tail] h Uh.
  - by rewrite lt_min=> /andP[small _]; exact: near_head h Uh small.
  by rewrite lt_min=> /andP[_ small]; exact: near_tail j in_tail h Uh small.
have [r [r0 all_in]] := common (enum 'I_m).
exists r; split=> // h Uh smaller v.
have coordinate_small i : `|D (x+h) (e i)-D x (e i)| <= c.
  have in_enum : i \in enum 'I_m by rewrite mem_enum.
  exact (ltW (@all_in i in_enum h Uh smaller)).
pose A := D (x+h)-D x.
have expansion : A v = \sum_(i < m) v i*(D (x+h) (e i)-D x (e i)).
  rewrite -{1}(euclidean_coordinate_expansion v) -hom_as_linearE linear_sum.
  apply: eq_bigr=> i _.
  rewrite linearZ hom_as_linearE.
  change ((v i)*A (e i) = v i*(D (x+h) (e i)-D x (e i))).
  exact (congr1 (fun z : R^o => v i*z)
    (linB (@hom_eval_linear R X R^o (e i)) (D (x+h)) (D x))).
change (`|A v| <= eps*NX v).
rewrite expansion.
apply: le_trans (ler_norm_sum _ _ _) _.
have summand i : `|v i*(D (x+h) (e i)-D x (e i))| <= NX v*c.
  by rewrite normrM; apply: ler_pM (euclidean_coordinate_norm_bound i v) (coordinate_small i); exact: normr_ge0.
have total : (\sum_(i < m) `|v i*(D (x+h) (e i)-D x (e i))|) <= \sum_(i < m) NX v*c.
  by apply: ler_sum=> i _; exact: summand.
apply: le_trans total _.
rewrite sumr_const card_ord -mulr_natr.
have regroup : NX v * c * m%:R = (c * m%:R)*NX v by ring.
rewrite regroup.
have ratio : c * m%:R <= eps.
  rewrite /c mulrAC ler_pdivrMr //.
  have dim_le : (m%:R : R) <= m.+1%:R by rewrite ler_nat leqnSn.
  exact (@ler_wpM2l R eps (ltW eps0) _ _ dim_le).
exact (@ler_wpM2r R (NX v) (inner_norm_nonnegative (@euclidean_inner_productP R m) v) _ _ ratio).
Qed.

End DecayJetAverageCoordinates.
