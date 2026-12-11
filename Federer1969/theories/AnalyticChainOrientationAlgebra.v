(** Federer (1969), 4.2.28, p. 433: the algebra of the orientation of an
    analytic block.  "Choosing f_(m+1), ..., f_n, g according to the
    definition in 3.4.5 and letting
      xi = D^(n-m)(Df_(m+1) ^ ... ^ Df_n),   zeta = xi / |xi|
    we see that zeta | B is an m-vectorfield orienting B."
    This file treats one point: for an independent family a of n - m
    covectors (the differentials Df_(m+1)(x), ..., Df_n(x)), the m-vector
    xi = D^(n-m)(a_1 ^ ... ^ a_(n-m)) is nonzero, simple when m > 0
    (1.6.3, p. 24), and its associated subspace (1.6.1, p. 23) is the common
    kernel of the a_i (1.6.3, p. 25).  D^(n-m) is the duality of 1.5.2,
    p. 22, for the standard orientation e_1 ^ ... ^ e_n of R^n; its value
    has degree n - (n - m), identified with m by [exterior_reindex].  The
    m-vector zeta = xi / |xi| has Euclidean length one.  Finally xi is the
    Hodge star (1.7.8, p. 34) of the product of the vectors polar to the
    a_i, used for continuity in AnalyticChainOrientationField.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  FiniteIndependence FiniteSpans FiniteDualDimension EuclideanInnerProduct
  InnerProductUP InnerPolarity InnerExterior InnerExteriorProducts
  ExteriorGrading ExteriorHomogeneousProducts ExteriorNorm
  ExteriorNormNaturality ExteriorFrameUnitNorm ExteriorDeterminant
  AlternatingCoordinates OneFormIdentification OneFormProducts
  AssociatedSubspace SimpleElementary SimpleProducts IndependentProducts
  SimpleCovectors CovectorSimpleProducts DualityMaps DualityIsomorphism
  DualitySimplicity DualityAnnihilator HodgeMaps Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AnalyticBlockOrientationAlgebra.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Hypothesis hmn : (m <= n)%N.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hip := (@euclidean_inner_productP R n).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation vol := (e_lambda e (ord_tuple n)).
Local Notation q := (n - m)%N.
Local Notation hq := (leq_subr m n).

(** Source for [analytic_block_covector]: Federer 4.2.28, p. 433, the
    (n-m)-covector Df_(m+1) ^ ... ^ Df_n in the formula for xi, written for
    an arbitrary family a of n - m covectors (definition). *)
Definition analytic_block_covector (a : 'I_q -> Hom X R^o) :
    A_m X R^o q :=
  one_forms_wedge h2 (scalar_bilinear R) (1 : R^o) (fun i => one_form (a i)).

(** Source for [analytic_block_xi]: Federer 4.2.28, p. 433,
    "xi = D^(n-m)(Df_(m+1) ^ ... ^ Df_n)", the duality D^(n-m) of 1.5.2,
    p. 22, for the standard orientation of R^n; the degree n - (n - m) is
    identified with m (definition). *)
Definition analytic_block_xi (a : 'I_q -> Hom X R^o) : exterior_power X m :=
  exterior_reindex (subKn hmn) (D_upper h2 vol hq (analytic_block_covector a)).

(** Source for [analytic_block_zeta]: Federer 4.2.28, p. 433,
    "zeta = xi/|xi|" (definition; |xi| is the Euclidean norm of 1.8.1). *)
Definition analytic_block_zeta (a : 'I_q -> Hom X R^o) : exterior_power X m :=
  (exterior_norm h2 hip (analytic_block_xi a))^-1 *: analytic_block_xi a.

(** Source for [analytic_block_volume_nonzero]: supporting lemma for
    Federer 4.2.28, p. 433: the standard orientation e_1 ^ ... ^ e_n of R^n
    has length one (1.8.1, p. 38), hence is nonzero. *)
Lemma analytic_block_volume_nonzero : vol != 0.
Proof.
apply/eqP=> h0; have := @euclidean_top_product_unit_norm R h2 n.
by rewrite h0 exterior_norm_zero => /eqP; rewrite eq_sym oner_eq0.
Qed.

(** Source for [analytic_block_covector_nonzero]: supporting lemma for
    Federer 4.2.28, p. 433: Df_(m+1) ^ ... ^ Df_n is nonzero because the
    differentials are linearly independent (3.4.5, p. 321; 1.6.1, p. 24). *)
Lemma analytic_block_covector_nonzero (a : 'I_q -> Hom X R^o) :
  finite_independent a -> analytic_block_covector a != 0.
Proof.
move=> ha; rewrite /analytic_block_covector -Omega_product Omega_m_nonzero.
exact: independent_product_nonzero.
Qed.

(** Source for [analytic_block_covector_simple]: supporting lemma for
    Federer 4.2.28, p. 433: a product of one-forms is a simple covector
    (1.6.3, p. 24). *)
Lemma analytic_block_covector_simple (a : 'I_q -> Hom X R^o) :
  simple_covector h2 (analytic_block_covector a).
Proof. by exists (fun i => one_form (a i)). Qed.

(** Source for [analytic_block_reindex_simple]: supporting lemma for
    Federer 4.2.28, p. 433: identifying the degree n - (n - m) with m
    preserves simplicity (1.6.1, p. 23). *)
Lemma analytic_block_reindex_simple k l (h : k = l)
    (y : exterior_power X k) :
  simple y -> simple (exterior_reindex h y).
Proof. by case: l / h. Qed.

(** Source for [analytic_block_reindex_associated]: supporting lemma for
    Federer 4.2.28, p. 433: identifying the degree n - (n - m) with m
    preserves the associated subspace (1.6.1, p. 23). *)
Lemma analytic_block_reindex_associated k l (h : k = l)
    (y : exterior_power X k) v :
  FedererSimple.T (exterior_reindex h y) v <-> FedererSimple.T y v.
Proof. by case: l / h. Qed.

(** Source for [analytic_block_xi_nonzero]: supporting lemma for Federer
    4.2.28, p. 433: xi is nonzero, since D^(n-m) is an isomorphism (1.5.2,
    p. 22) and Df_(m+1) ^ ... ^ Df_n is nonzero. *)
Lemma analytic_block_xi_nonzero (a : 'I_q -> Hom X R^o) :
  finite_independent a -> analytic_block_xi a != 0.
Proof.
move=> ha; apply/eqP=> h0.
have hdual i j : one_form (dual_basis he i) [tuple e j] =
    if i == j then 1 else 0.
  by rewrite one_formE dual_basisE eq_sym.
have hInj := bij_inj (@D_upper_isomorphism R h2 X n e
  (fun i => one_form (dual_basis he i)) he hdual q hq).
have hD : D_upper h2 vol hq (analytic_block_covector a) = 0.
  apply: val_inj; have := congr1 (fun y => component_val y) h0.
  by rewrite /analytic_block_xi exterior_reindexE /= => ->.
have hZ : analytic_block_covector a = 0.
  by apply: hInj; rewrite hD linear0.
by move/eqP: hZ; apply/negP; exact: analytic_block_covector_nonzero.
Qed.

(** Source for [analytic_block_xi_simple]: Federer 4.2.28, p. 433, part of
    "zeta | B is an m-vectorfield orienting B": xi is a simple m-vector, by
    1.6.3, p. 24 (D^p of a nonzero simple covector is simple when its
    degree n - p is positive). *)
Lemma analytic_block_xi_simple (a : 'I_q -> Hom X R^o) :
  (0 < m)%N -> finite_independent a -> simple (analytic_block_xi a).
Proof.
move=> hm ha; apply: analytic_block_reindex_simple.
apply: (@D_upper_simple_nonzero R h2 X n e he vol q hq).
- by rewrite ltn_subrL hm (leq_trans hm hmn).
- exact: analytic_block_covector_nonzero.
exact: analytic_block_covector_simple.
Qed.

(** Source for [analytic_block_xi_associated]: Federer 4.2.28, p. 433,
    part of "zeta | B is an m-vectorfield orienting B": the subspace
    associated with xi (1.6.1, p. 23) is the common kernel of the covectors
    a_i, because the associated subspace of D^p(phi) is the annihilator of
    that of phi (1.6.3, p. 25) and the latter is spanned by the factors of
    the nonzero product phi (1.6.1, p. 24). *)
Lemma analytic_block_xi_associated (a : 'I_q -> Hom X R^o) v :
  finite_independent a ->
  (FedererSimple.T (analytic_block_xi a) v <-> forall i, a i v = 0).
Proof.
move=> ha; rewrite analytic_block_reindex_associated.
rewrite (@D_upper_associated_annihilator R h2 X n e he vol q hq _
  analytic_block_volume_nonzero (analytic_block_covector_nonzero ha)
  (analytic_block_covector_simple a)).
have hP := independent_product_nonzero h2 ha.
have hSpan b : covector_subspace h2 (analytic_block_covector a) b <->
    in_finite_span a b.
  rewrite /analytic_block_covector -Omega_product covector_associated_Omega.
  exact: product_associated_space.
split=> [hAll i|hAll b /hSpan [c ->]].
- apply: hAll; apply/hSpan.
  exists (fun j => if j == i then 1 else 0).
  rewrite (bigD1 i) //= eqxx scale1r big1 ?addr0 // => j /negPf ->.
  by rewrite scale0r.
- apply: (big_ind (fun f : Hom X R^o => f v = 0)).
  + exact: hom_zeroE.
  + by move=> f g hf hg; rewrite hom_addE hf hg addr0.
  by move=> i _; rewrite hom_scaleE hAll scaler0.
Qed.

(** Source for [analytic_block_xi_norm_positive]: supporting lemma for
    Federer 4.2.28, p. 433: |xi| > 0, so that zeta = xi/|xi| is defined. *)
Lemma analytic_block_xi_norm_positive (a : 'I_q -> Hom X R^o) :
  finite_independent a -> 0 < exterior_norm h2 hip (analytic_block_xi a).
Proof.
move=> ha; rewrite lt_def exterior_norm_nonnegative andbT.
by rewrite exterior_norm_eq0; exact: analytic_block_xi_nonzero.
Qed.

(** Source for [analytic_block_zeta_unit]: Federer 4.2.28, p. 433, part of
    "zeta | B is an m-vectorfield orienting B": |zeta| = 1. *)
Lemma analytic_block_zeta_unit (a : 'I_q -> Hom X R^o) :
  finite_independent a -> exterior_norm h2 hip (analytic_block_zeta a) = 1.
Proof.
move=> ha; have hp := analytic_block_xi_norm_positive ha.
rewrite /analytic_block_zeta exterior_norm_scale ger0_norm ?invr_ge0 ?ltW //.
by rewrite mulVf // lt0r_neq0.
Qed.

(** Source for [analytic_block_zeta_simple]: Federer 4.2.28, p. 433, part
    of "zeta | B is an m-vectorfield orienting B": zeta is simple. *)
Lemma analytic_block_zeta_simple (a : 'I_q -> Hom X R^o) :
  (0 < m)%N -> finite_independent a -> simple (analytic_block_zeta a).
Proof.
move=> hm ha; exact: (simple_scale _ hm (analytic_block_xi_simple hm ha)).
Qed.

(** Source for [analytic_block_zeta_associated]: Federer 4.2.28, p. 433,
    part of "zeta | B is an m-vectorfield orienting B": the subspace
    associated with zeta is the common kernel of the a_i. *)
Lemma analytic_block_zeta_associated (a : 'I_q -> Hom X R^o) v :
  finite_independent a ->
  (FedererSimple.T (analytic_block_zeta a) v <-> forall i, a i v = 0).
Proof.
move=> ha; have hp := analytic_block_xi_norm_positive ha.
rewrite /analytic_block_zeta associated_scale_nonzero.
  exact: analytic_block_xi_associated.
by rewrite invr_eq0 lt0r_neq0.
Qed.

(** Source for [analytic_block_xi_hodge]: supporting lemma for Federer
    4.2.28, p. 433: if u_i is the vector polar to a_i (1.7.1, p. 27), then
    xi is the Hodge star (1.7.8, p. 34) of u_1 ^ ... ^ u_(n-m), because the
    polarity gamma_(n-m) sends this product to a_1 ^ ... ^ a_(n-m) (1.7.5,
    p. 31). *)
Lemma analytic_block_xi_hodge (a : 'I_q -> Hom X R^o) (u : 'I_q -> X) :
  (forall i v, a i v = ip v (u i)) ->
  analytic_block_xi a =
    exterior_reindex (subKn hmn) (hodge_vector h2 hip vol hq
      (e_lambda u (ord_tuple q))).
Proof.
move=> hu; rewrite /analytic_block_xi /hodge_vector.
rewrite inner_exterior_product_covectors /analytic_block_covector.
congr (exterior_reindex _ (D_upper _ _ _ (one_forms_wedge _ _ _ _))).
apply: funext=> i; apply: (can_inj (@one_homK R X R^o)); rewrite one_formK.
by apply: hom_ext=> v; rewrite one_homE inner_polarityE hu.
Qed.
End AnalyticBlockOrientationAlgebra.
