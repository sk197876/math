(** OpenAI (2026), Lemma 2.9. A uniform bound for the
    change of frame under Gram--Schmidt orthonormalisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals classical_sets lra ring.
From Federer Require Import TensorUP Hom AlgebraUP RealNormUP GrassmannAbbreviations
  FiniteCoordinates LinearBasis FiniteIndependence EuclideanLinearMaps
  OrthonormalFamilies OrthonormalisationUP OrthogonalMaps OrthogonalBasisCriteria
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerNormDifferential HilbertFormCompactness AdjointLaws EuclideanAdjoint
  EuclideanHomOperator EuclideanHomInnerCharts EuclideanHomCompositionBound
  EuclideanEndomorphismAlgebra OsculatingOrthogonalFrame NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps PositiveGramSchmidtUP
  PositiveGramSchmidtSealed PositiveGramSchmidtOrthonormal PositiveGramSchmidtSmooth
  EuclideanFrameAssemblySmooth OrthonormalProjection FinitePrefixes InnerNormalization
  Bilinear InnerProductLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalGram.
Variables (R : realType) (V : lmodType R) (B : V -> V -> R)
  (hB : is_inner_product B) (m : nat).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation gs := (is_positive_gram_schmidt hB).
Local Notation on := (orthonormal_family B).
Local Notation normal := (inner_normalize hB).

(** Source for [aer_horizontal_normalise]: blueprint
    lt:gaussian and Federer (1969), 1.7.1, p. 28.
    Normalising a nonzero vector at most doubles
    its distance from a unit vector. *)
Lemma aer_horizontal_normalise (u z : V) :
  u != 0 -> N z = 1 -> N (normal u-z) <= 2*N (u-z).
Proof.
move=> nz unit.
have d : N (normal u-u) <= N (u-z).
  have eqn : normal u-u = (1-N u) *: normal u.
    by rewrite scalerBl scale1r inner_normalizeK.
  by rewrite eqn inner_normZ inner_normalize_norm // mulr1 distrC -unit;
    exact (inner_norm_reverse_triangle hB _ _).
have t := inner_norm_triangle hB (normal u-u) (u-z).
by rewrite addrA subrK in t; lra.
Qed.

(** Source for [aer_horizontal_off_diagonal]: blueprint
    lt:gaussian. Compare the coefficient with the
    vanishing coefficient in the reference frame. *)
Lemma aer_horizontal_off_diagonal (u v z w : V) (d K : R) :
  N z = 1 -> N v = 1 -> B z w = 0 ->
  N (u-z) <= d -> N (v-w) <= K*d ->
  `|B u v| <= (1+K)*d.
Proof.
move=> a b zero x y.
have eqn : B u v = B (u-z) v+B z (v-w).
  by rewrite (bilBl (inner_bilinear hB)) (bilBr (inner_bilinear hB)) zero subr0 subrK.
have lo := inner_cauchy hB (u-z) v.
have hi := inner_cauchy hB z (v-w).
rewrite b mulr1 in lo; rewrite a mul1r in hi.
rewrite eqn mulrDl mul1r; apply: (le_trans (ler_normD _ _)).
exact (lerD (le_trans lo x) (le_trans hi y)).
Qed.

(** Source for [aer_horizontal_gram]: blueprint lt:gaussian
    and Federer (1969), 3.2.47, p. 282. Induct on the
    number of columns. All preceding columns enter the
    estimate for the projection of the next one. *)
Theorem aer_horizontal_gram :
  exists K : R, 0 <= K /\
  forall (u v z : 'I_m -> V) d, gs u v -> on z -> 0 <= d ->
    (forall i, N (u i-z i) <= d) -> forall i, N (v i-z i) <= K*d.
Proof.
have step k : exists K : R, 0 <= K /\
    forall (u v z : 'I_m -> V) d, gs u v -> on z -> 0 <= d ->
    (forall i, N (u i-z i) <= d) ->
    forall i, (val i < k)%N -> N (v i-z i) <= K*d.
  elim: k=> [|k [K [kn prev]]].
  - exists 0; split=> // u v z d _ _ _ _ i; by rewrite ltn0.
  have cn := mulr_ge0 (ler0n R m) (addr_ge0 ler01 kn).
  exists (2*(1+m%:R*(1+K))); split; first by lra.
  move=> u v z d gv oz dn near i idx.
  have ov := orthonormalisation_orthonormal (positive_gram_schmidt_orthonormalisation gv).
  have zv := orthonormal_norm1 hB oz.
  have vv := orthonormal_norm1 hB ov.
  pose h := ltnW (ltn_ord i).
  pose f := family_prefix h v.
  pose P := orthonormal_projection hB f (u i).
  have bound : N P <= m%:R*((1+K)*d).
    have rank : (val i)%:R <= (m%:R:R) by rewrite ler_nat.
    have pos := mulr_ge0 (addr_ge0 ler01 kn) dn.
    apply: le_trans (ler_wpM2r pos rank).
    have count : (val i)%:R*((1+K)*d) = \sum_(j < val i) ((1+K)*d).
      by rewrite sumr_const card_ord -[RHS]mulr_natl.
    rewrite count.
    apply: (le_trans (real_seminorm_sum GN.1 _)); apply: ler_sum=> j _.
    pose j0 := widen_ord h j.
    have ji : (val j0 < val i)%N := ltn_ord j.
    have diff : i != j0 by apply/eqP=> eqn; rewrite eqn ltnn in ji.
    have ik : (val i <= k)%N by rewrite -ltnS.
    have old := prev u v z d gv oz dn near j0 (leq_trans ji ik).
    rewrite inner_normZ inner_coordinateE.
    change (`|B (u i) (v j0)| * N (v j0) <= (1+K)*d).
    rewrite vv mulr1.
    exact (aer_horizontal_off_diagonal (zv i) (vv j0)
      (orthonormal_distinct oz diff) (near i) old).
  have residual : N (u i-P-z i) <= (1+m%:R*(1+K))*d.
    rewrite addrAC mulrDl mul1r -mulrA.
    apply: (le_trans (inner_norm_triangle hB _ _)); rewrite inner_normN.
    exact (lerD (near i) bound).
  rewrite (positive_gram_schmidt_equation gv i) -mulrA.
  exact (le_trans (aer_horizontal_normalise (positive_gram_schmidt_nonzero gv i)
    (zv i)) (ler_wpM2l (ler0n R 2) residual)).
have [K [kn law]] := step m.
exists K; split=> // u v z d gv oz dn near i.
exact (law u v z d gv oz dn near i (ltn_ord i)).
Qed.
End HorizontalGram.
