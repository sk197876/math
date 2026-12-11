(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    2.1 (mr:notation): the facts of the notation miniremark used later:
    |J(A)| equals the Jacobian |wedge_n A| of Federer 1.7.5 and 3.2.1, the
    comparison ||A|| <= |A|, the identities 2.1(1) and 2.1(2) for Allard's
    rank-one maps, and sigma_1(X) = ||X||. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP Adjoint AdjointUP HomInner
  EuclideanHomInnerCharts HodgeMaps ExteriorMaps FiniteExteriorPowers
  ExteriorDeterminant ExteriorPowers ExteriorHomogeneousProducts
  EuclideanLinearMaps ExteriorNorm InnerExterior InnerExteriorLowDegrees
  HodgeIsometry EuclideanStiefelInnerSplitting TopExteriorNorm
  ExteriorOperatorEstimate EuclideanLinearJacobian ExteriorOperatorNorm
  LinearBasis OrthonormalFamilies ExteriorGrading OperatorNormUP OperatorNorm
  FiniteIndependence FiniteSpans FiniteSpanSpace GrassmannSubspaces
  ModuleQuotient SubspaceCarrier HomOperatorNorm.
From DPGPR Require Import DgprSingularValueUP DgprSingularValue DgprHomNorms.
From Kolasinski2026 Require Import HsysNotation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Facts.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation NZ := (inner_norm hZ).

(** Source for [hsys_hom_normE]: Kolasiński (2026), 2.1, the norm |A| = (A •
    A)^(1/2); identification of [hsys_hom_norm] with the norm [hom_norm] of
    Federer 1.7.9. *)
Lemma hsys_hom_normE (A : Hom X Z) :
  hsys_hom_norm A = hom_norm hX hZ heX A.
Proof.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
by rewrite (inner_norm_sqr (hom_inner_productP hX hZ heX)).
Qed.

(** Source for [hsys_top_vector_norm]: Kolasiński (2026), 2.1, the unit
    (n+1)-vector e_1 wedge ... wedge e_(n+1); Federer 1.7.5. *)
Lemma hsys_top_vector_norm : exterior_norm h2 hZ (hsys_top_vector R n) = 1.
Proof.
exact: (orthonormal_product_unit_norm h2 hZ
  (@euclidean_coordinate_orthonormal_family R n.+1)).
Qed.

(** Source for [hsys_source_top_vector_norm]: Kolasiński (2026), 2.1, the unit
    n-vector e_1 wedge ... wedge e_n; Federer 1.7.5. *)
Lemma hsys_source_top_vector_norm :
  exterior_norm h2 hX (hsys_source_top_vector R n) = 1.
Proof.
exact: (orthonormal_product_unit_norm h2 hX
  (@euclidean_coordinate_orthonormal_family R n)).
Qed.

(** Source for [hsys_exterior_norm_reindex]: Kolasiński (2026), 2.1,
    definition of J(A); transport of the exterior norm of Federer 1.7.5 along
    a degree equality. Supporting lemma. *)
Lemma hsys_exterior_norm_reindex (V : lmodType R) (B : V -> V -> R)
    (hB : is_inner_product B) p q (h : p = q) (x : exterior_power V p) :
  exterior_norm h2 hB (exterior_reindex h x) = exterior_norm h2 hB x.
Proof. by case: q / h. Qed.

(** Source for [hsys_first_inverse_norm]: Kolasiński (2026), 2.1, definition
    of J(A); the identification of wedge_1 V with V preserves the norm,
    Federer 1.7.5. Supporting lemma. *)
Lemma hsys_first_inverse_norm (V : lmodType R) (B : V -> V -> R)
    (hB : is_inner_product B) (x : exterior_power V 1) :
  inner_norm hB (exterior_first_inverse V x) = exterior_norm h2 hB x.
Proof.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite exterior_norm_square -(exterior_inner_first h2 hB).
by rewrite exterior_first_inverseK.
Qed.

(** Source for [hsys_J_norm_wedge]: Kolasiński (2026), 2.1, |J(A)| = |A e_1
    wedge ... wedge A e_n|, since the Hodge star of Federer 1.7.8 preserves
    the norm. *)
Lemma hsys_J_norm_wedge (A : Hom X Z) :
  NZ (hsys_J A) = exterior_norm h2 hZ
    (exterior_power_map (hom_as_linear A) n (hsys_source_top_vector R n)).
Proof.
rewrite /hsys_J hsys_first_inverse_norm hsys_exterior_norm_reindex.
exact: (hodge_vector_norm heZ hsys_top_vector_norm (leqnSn n)).
Qed.

(** Source for [hsys_J_norm]: Kolasiński (2026), 2.1, |J(A)| = ||wedge_n A|| =
    |wedge_n A|, the n dimensional Jacobian of Federer 3.2.1 (formalised as
    [euclidean_linear_jacobian]). *)
Lemma hsys_J_norm (A : Hom X Z) :
  NZ (hsys_J A) = euclidean_linear_jacobian n A.
Proof.
rewrite hsys_J_norm_wedge /euclidean_linear_jacobian.
by rewrite (top_exterior_operator_unit_value hZ heX (hom_as_linear A)
  hsys_source_top_vector_norm).
Qed.

(** Source for [hsys_J_norm_orthonormal]: Kolasiński (2026), 2.1, |wedge_n A| =
    |A v_1 wedge ... wedge A v_n| for every orthonormal basis v of R^n;
    Federer 1.7.6. *)
Lemma hsys_J_norm_orthonormal (A : Hom X Z) (v : 'I_n -> X) :
  orthonormal_family (@euclidean_inner_product R n) v ->
  NZ (hsys_J A) =
    exterior_norm h2 hZ (e_lambda (fun i => A (v i)) (ord_tuple n)).
Proof.
move=> hv; rewrite hsys_J_norm /euclidean_linear_jacobian.
rewrite (top_exterior_operator_unit_value hZ heX (hom_as_linear A)
  (orthonormal_product_unit_norm h2 hX hv)).
by rewrite exterior_map_indexed_product.
Qed.

(** Source for [hsys_operator_norm_le]: Kolasiński (2026), 2.1, ||A|| <= |A|;
    Federer 1.7.6 and 1.7.9 ([hom_operator_norm_comparison]). *)
Lemma hsys_operator_norm_le (A : Hom X Z) :
  linear_operator_norm hX hZ heX (hom_as_linear A) <= hsys_hom_norm A.
Proof.
by rewrite hsys_hom_normE; exact: (hom_operator_norm_comparison hX hZ heX A).1.
Qed.

(** Source for [hsys_map_norm_le]: Kolasiński (2026), 2.1, |A(v)| <=
    ||A|| |v| <= |A| |v|; Federer 1.7.6. *)
Lemma hsys_map_norm_le (A : Hom X Z) (v : X) :
  NZ (A v) <= hsys_hom_norm A * inner_norm hX v.
Proof.
apply: le_trans (linear_operator_norm_bound hX hZ heX (hom_as_linear A) v) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: hsys_operator_norm_le.
Qed.

End Facts.

Section SingularValueOne.
Variable R : realType.
Variables V W : lmodType R.
Variables (B : V -> V -> R) (C : W -> W -> R).
Hypotheses (hB : is_inner_product B) (hC : is_inner_product C).
Variables (d : nat) (e : 'I_d -> V).
Hypothesis he : is_basis e.
Hypothesis hd : (0 < 1 <= d)%N.

(** Source for [hsys_sv_one]: Kolasiński (2026), 2.1, last sentence:
    sigma_1(X) = ||X||, for the singular value [dgpr_sv] of De Philippis,
    Gennaioli, Pigati and Rindler (2026), section 2, and the operator norm of
    Federer 1.7.6. *)
Lemma hsys_sv_one (A : Hom V W) :
  dgpr_sv hB hC he hd A = linear_operator_norm hB hC he (hom_as_linear A).
Proof.
apply/eqP; rewrite eq_le dgpr_sv_le_operator_norm /=.
have [_ [x [hx1 hAx]]] := linear_operator_normP hB hC he (hom_as_linear A).
rewrite hom_as_linearE in hAx; rewrite -hAx.
have [x0|hx0] := eqVneq x 0.
  by rewrite x0 linear0 inner_norm0 dgpr_sv_ge0.
pose f := fun _ : 'I_1 => x.
have hf : finite_independent f.
  move=> c hc i; rewrite ord1; rewrite big_ord1 in hc; apply/eqP.
  by move/eqP: hc; rewrite scaler_eq0 (negbTE hx0) orbF.
pose P := @GrassmannSubspace R V 1 (finite_span_subspace f)
  (ex_intro _ (finite_span_basis f) (finite_span_basisP hf)).
apply: (@dgpr_sv_lower _ _ _ _ _ hB hC _ _ he 1 hd A P) => w [c ->] hw1.
rewrite big_ord1 in hw1 *; rewrite linearZ inner_normZ.
rewrite inner_normZ in hw1.
have hc1 : 1 <= `|c (ord0 : 'I_1)|.
  by have := ler_wpM2l (normr_ge0 (c ord0)) hx1; rewrite mulr1 hw1.
rewrite -[X in X <= _]mul1r.
by apply: ler_wpM2r; [exact: inner_norm_nonnegative | exact: hc1].
Qed.

End SingularValueOne.

Section RankOne.
Variable R : realType.
Variables k N : nat.
Local Notation Y := (R_n R k).
Local Notation W := (R_n R N).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hW := (@euclidean_inner_productP R N).
Local Notation heY := (@coordinate_basisP R k).

(** Source for [hsys_rank_one_allard]: Kolasiński (2026), 2.1(1): (omega . b)
    • Z = omega(Z^*(b)); Allard (1972), 2.3(4), formalised in DPGPR as
    [dgpr_rank_one_inner]. *)
Lemma hsys_rank_one_allard (omega : Hom Y R^o) (b : W) (A : Hom Y W) :
  euclidean_hom_inner_product (dgpr_rank_one omega b) A =
  omega (inner_adjoint hY hW heY (hom_as_linear A) b).
Proof. exact: dgpr_rank_one_inner. Qed.

(** Source for [hsys_rank_one_gradient]: Kolasiński (2026), 2.1(2):
    (Dphi(y) . b) • Z = b • Z(grad phi(y)), stated for a covector omega
    with gradient g. *)
Lemma hsys_rank_one_gradient (omega : Hom Y R^o) (g : Y) (b : W)
    (A : Hom Y W) :
  (forall w, omega w = euclidean_inner_product g w) ->
  euclidean_hom_inner_product (dgpr_rank_one omega b) A =
  euclidean_inner_product b (A g).
Proof.
move=> hg; rewrite hsys_rank_one_allard hg.
rewrite (inner_adjointP hY hW heY (hom_as_linear A)).
by rewrite hom_as_linearE (inner_symmetric hW).
Qed.

End RankOne.
