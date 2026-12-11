(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    2.7 (def:K) and 2.8 (lem:K): the set Psi_kappa and its properties, in
    the form required by the hypotheses on K of De Philippis, Gennaioli,
    Pigati and Rindler (2026), Theorem 1.1 ([dgpr_main_hypotheses]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP InnerProductLaws
  InnerNormInequalities HomInner OperatorNorm HomOperatorNorm
  EuclideanLinearMaps LinearBasis OrthonormalFamilies OrthonormalParseval
  EuclideanStiefelInnerSplitting TraceDefinition RealNormUP NormMetric
  FiniteNormEquivalence HomSpaceNormTopology InnerConvex ConvexHull TensorUP
  HilbertFormCompactness Bilinear SymmetricEndomorphisms SymmetricEigenbasis
  EigenbasisUP FiniteIndependence FiniteSpans FiniteSpanSpace
  GrassmannSubspaces ModuleQuotient SubspaceCarrier ExteriorNorm
  ExteriorPowers ExteriorGrading HomSpaceTopology.
From DPGPR Require Import DgprHomNorms DgprOrthonormalCoordinates
  DgprSingularValueUP DgprSingularValue.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts HsysHadamard.
From Kolasinski2026 Require Import HsysAdmissible HsysDistortionImage
  HsysAdmissibleClosed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistortionSet.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation dotX := (@euclidean_inner_product R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation hH := (hom_inner_productP hZ hZ heZ).
Local Notation NH := (hom_norm hZ hZ heZ).
Local Notation hNH := (inner_norm_real_norm hH).
Local Notation M := (real_norm_metric_space hNH).

(** Source for [hsys_distortion_generators]: Kolasiński (2026), 2.7, the
    set of Y(A) for A in Hom(R^n, R^(n+1)) with 0 < |A|^n <= kappa |J(A)|. *)
Definition hsys_distortion_generators (kappa : R) : set (Hom Z Z) :=
  [set Y | exists A : Hom X Z, [/\ 0 < hsys_hom_norm A ^+ n,
    hsys_hom_norm A ^+ n <= kappa * NZ (hsys_J A) & Y = hsys_Y A]].

(** Source for [hsys_Psi]: Kolasiński (2026), 2.7, Psi_kappa is the
    closure in Hom(R^(n+1), R^(n+1)) of the convex hull of
    [hsys_distortion_generators]; the convex hull is that of Federer
    2.10.2(1) ([convex_hull]), the topology that of the norm |.| of 2.1,
    as in the record [dgpr_main_hypotheses] of DPGPR. *)
Definition hsys_Psi (kappa : R) : set M :=
  closure (convex_hull (hsys_distortion_generators kappa) : set M).

(** Source for [hsys_Y_Psi]: Kolasiński (2026), 2.7, last sentence: Y(A)
    is in Psi_kappa whenever 0 < |A|^n <= kappa |J(A)|. *)
Lemma hsys_Y_Psi (kappa : R) (A : Hom X Z) :
  0 < hsys_hom_norm A ^+ n -> hsys_hom_norm A ^+ n <= kappa * NZ (hsys_J A) ->
  hsys_Psi kappa (hsys_Y A).
Proof.
move=> hpos hk; apply: subset_closure; apply: convex_hull_includes.
by exists A.
Qed.

(** Source for [hsys_generators_admissible]: Kolasiński (2026), proof of
    2.8, second paragraph: each generator Y(A) is symmetric, non-negative,
    has trace 1, and satisfies 2.8(2) with an admissible N. *)
Lemma hsys_generators_admissible (kappa : R) : (0 < n)%N ->
  hsys_distortion_generators kappa `<=` hsys_distortion_admissible kappa.
Proof.
move=> hn _ [A [hpos hk ->]].
have hA : A != 0.
  apply: contraTneq hpos => ->.
  have -> : hsys_hom_norm (0 : Hom X Z) = 0.
    by rewrite /hsys_hom_norm inner_norm0.
  by rewrite expr0n eqn0Ngt hn /= ltxx.
split.
- exact: hsys_Y_symmetric.
- exact: hsys_Y_nonnegative.
- exact: hsys_Y_trace.
have [nu [hnu hKS]] := hsys_Y_condition_KS hn hpos hk.
by exists (hsys_line_projection nu); split=> //;
  exact: hsys_line_projection_admissible.
Qed.

(** Source for [hsys_Psi_admissible]: Kolasiński (2026), proof of 2.8,
    third paragraph: each X in Psi_kappa is symmetric, non-negative, has
    trace 1, and satisfies 2.8(2) with some admissible N. *)
Lemma hsys_Psi_admissible (kappa : R) : (0 < n)%N ->
  hsys_Psi kappa `<=` hsys_distortion_admissible kappa.
Proof.
move=> hn Y hY; apply: hsys_distortion_admissible_closed.
have hsub : (convex_hull (hsys_distortion_generators kappa) : set M) `<=`
    (hsys_distortion_admissible kappa : set M).
  apply: convex_hull_least; first exact: hsys_generators_admissible.
  exact: hsys_distortion_admissible_convex.
exact: (closureS hsub hY).
Qed.

(** Source for [hsys_Psi_hom_norm]: Kolasiński (2026), proof of 2.8, third
    paragraph: |X| <= trace X = 1 for X in Psi_kappa, so that Psi_kappa is
    bounded. *)
Lemma hsys_Psi_hom_norm (kappa : R) (Y : Hom Z Z) : (0 < n)%N ->
  hsys_Psi kappa Y -> NH Y <= 1.
Proof.
move=> hn /(hsys_Psi_admissible hn) [hs hp ht _].
by rewrite -ht; exact: hsys_hom_norm_le_trace.
Qed.

(** Source for [hsys_Psi_map_le]: Kolasiński (2026), 2.8 and 2.1: |X(w)|
    <= ||X|| |w| <= |X| |w| <= |w| for X in Psi_kappa; used in the proof
    of 4.6. *)
Lemma hsys_Psi_map_le (kappa : R) (Y : Hom Z Z) (w : Z) : (0 < n)%N ->
  hsys_Psi kappa Y -> NZ (Y w) <= NZ w.
Proof.
move=> hn hY.
apply: le_trans (linear_operator_norm_bound hZ hZ heZ (hom_as_linear Y) w) _.
rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r.
  exact: inner_norm_nonnegative.
apply: le_trans (hom_operator_norm_comparison hZ hZ heZ Y).1 _.
exact: hsys_Psi_hom_norm hY.
Qed.

(** Source for [hsys_Psi_compact]: Kolasiński (2026), 2.8: Psi_kappa is
    compact, being closed and contained in the compact unit ball
    ([finite_norm_closed_ball_compact]). *)
Lemma hsys_Psi_compact (kappa : R) : (0 < n)%N -> compact (hsys_Psi kappa).
Proof.
move=> hn; have [m [u hu]] := hom_space_finite_basis heZ heZ.
apply: (subclosed_compact _ (@finite_norm_closed_ball_compact R _ _ u hu _ hNH
  0 1)); first exact: closed_closure.
by move=> Y hY; rewrite /= subr0; exact: hsys_Psi_hom_norm hY.
Qed.

(** Source for [hsys_closure_convex]: Kolasiński (2026), proof of 2.8,
    third paragraph: the closure of a convex set is convex. Supporting
    lemma. *)
Lemma hsys_closure_convex (C : set (Hom Z Z)) :
  is_inner_convex C -> is_inner_convex (closure (C : set M)).
Proof.
move=> hC X1 X2 /hsys_norm_closureP h1 /hsys_norm_closureP h2 t ht0 ht1.
apply/hsys_norm_closureP => e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [Y1 [hY1 hd1]] := h1 _ he2; have [Y2 [hY2 hd2]] := h2 _ he2.
exists ((1 - t) *: Y1 + t *: Y2); split; first exact: hC.
have -> : (1 - t) *: X1 + t *: X2 - ((1 - t) *: Y1 + t *: Y2) =
    (1 - t) *: (X1 - Y1) + t *: (X2 - Y2).
  by rewrite !scalerBr opprD addrACA.
apply: le_lt_trans (inner_norm_triangle hH _ _) _.
rewrite !inner_normZ ger0_norm ?subr_ge0 // ger0_norm //.
apply: le_lt_trans (_ : _ <= (1 - t) * (e / 2) + t * (e / 2)) _.
  by apply: lerD; apply: ler_wpM2l; rewrite ?subr_ge0 // ltW.
by rewrite -mulrDl subrK mul1r ltr_pdivrMr // ltr_pMr // ltr1n.
Qed.

(** Source for [hsys_Psi_convex]: Kolasiński (2026), 2.8: Psi_kappa is
    convex. *)
Lemma hsys_Psi_convex (kappa : R) : is_inner_convex (hsys_Psi kappa).
Proof. exact/hsys_closure_convex/convex_hull_convex. Qed.

(** Source for [hsys_hom_sumE]: Kolasiński (2026), proof of 2.8,
    evaluation of a finite sum of linear maps. Supporting lemma. *)
Lemma hsys_hom_sumE (I : finType) (F : I -> Hom X Z) x :
  (\sum_i F i) x = \sum_i F i x.
Proof.
by elim/big_rec2: _ => [|i y f _ <-]; rewrite ?hom_zeroE ?hom_addE.
Qed.

(** Source for [hsys_inclusion]: Kolasiński (2026), proof of 2.8, third
    paragraph: the inclusion A of R^n into R^(n+1), as the sum of Allard's
    rank-one maps (x |-> x • e_i) . e_i of 2.1. *)
Definition hsys_inclusion : Hom X Z :=
  \sum_(i < n) dgpr_rank_one
    (hom_of_linear (inner_coordinate hX (@coordinate_basis R n i)))
    (@coordinate_basis R n.+1 (widen_ord (leqnSn n) i)).

(** Source for [hsys_inclusionE]: Kolasiński (2026), proof of 2.8, third
    paragraph: A(e_i) = e_i. *)
Lemma hsys_inclusionE j : hsys_inclusion (@coordinate_basis R n j) =
  @coordinate_basis R n.+1 (widen_ord (leqnSn n) j).
Proof.
have ho := @euclidean_coordinate_orthonormal_family R n.
rewrite /hsys_inclusion hsys_hom_sumE (bigD1 j) // big1 => [|i hij].
  rewrite Monoid.mulm1 dgpr_rank_oneE hom_of_linearE inner_coordinateE.
  by rewrite ho eqxx scale1r.
rewrite dgpr_rank_oneE hom_of_linearE inner_coordinateE ho eq_sym.
by rewrite (negbTE hij) scale0r.
Qed.

(** Source for [hsys_inclusion_orthonormal]: Kolasiński (2026), proof of
    2.8, third paragraph: A(e_1), ..., A(e_n) are orthonormal. *)
Lemma hsys_inclusion_orthonormal :
  orthonormal_family dotZ (fun j => hsys_inclusion (@coordinate_basis R n j)).
Proof.
move=> i j; rewrite !hsys_inclusionE.
rewrite (@euclidean_coordinate_orthonormal_family R n.+1).
by congr (if _ then _ else _).
Qed.

(** Source for [hsys_inclusion_norm]: Kolasiński (2026), proof of 2.8,
    third paragraph: |A| = n^(1/2) for the inclusion A. *)
Lemma hsys_inclusion_norm : hsys_hom_norm hsys_inclusion = Num.sqrt n%:R.
Proof.
have ho := @euclidean_coordinate_orthonormal_family R n.
have hsq := hsys_hom_norm_sqr_orthonormal hsys_inclusion heX ho.
have h1 i : NZ (hsys_inclusion (@coordinate_basis R n i)) = 1.
  apply: inner_norm_value => //.
  by rewrite hsys_inclusion_orthonormal eqxx expr1n.
have hs : \sum_i NZ (hsys_inclusion (@coordinate_basis R n i)) ^+ 2 =
    n%:R.
  by under eq_bigr do rewrite h1 expr1n; rewrite sumr_const card_ord.
rewrite hs in hsq.
by rewrite -[LHS]ger0_norm ?inner_norm_nonnegative // -sqrtr_sqr hsq.
Qed.

(** Source for [hsys_inclusion_J]: Kolasiński (2026), proof of 2.8, third
    paragraph: |J(A)| = 1 for the inclusion A. *)
Lemma hsys_inclusion_J : NZ (hsys_J hsys_inclusion) = 1.
Proof.
rewrite (hsys_J_norm_orthonormal hsys_inclusion
  (@euclidean_coordinate_orthonormal_family R n)).
exact: (orthonormal_product_unit_norm _ hZ hsys_inclusion_orthonormal).
Qed.

(** Source for [hsys_Psi_nonempty]: Kolasiński (2026), proof of 2.8, third
    paragraph: Y(A) is in Psi_kappa for the inclusion A, since |A|^n =
    n^(n/2) <= kappa = kappa |J(A)|. *)
Lemma hsys_Psi_nonempty (kappa : R) : (0 < n)%N ->
  Num.sqrt n%:R ^+ n <= kappa -> exists Y, hsys_Psi kappa Y.
Proof.
move=> hn hk; exists (hsys_Y hsys_inclusion); apply: hsys_Y_Psi.
  by rewrite hsys_inclusion_norm exprn_gt0 // sqrtr_gt0 ltr0n.
by rewrite hsys_inclusion_norm hsys_inclusion_J mulr1.
Qed.

(** Source for [hsys_admissible_sv]: Kolasiński (2026), proof of 2.8, last
    paragraph: sigma_n(X) >= (2 kappa^2)^(-1); the eigenvector of N for
    its largest eigenvalue is chosen by [arg_maxP], and W is spanned by
    the remaining eigenvectors. sigma_n is the singular value [dgpr_sv] of
    DPGPR. *)
Lemma hsys_admissible_sv (kappa : R) (hk : (0 < n <= n.+1)%N) (Y : Hom Z Z) :
  hsys_distortion_admissible kappa Y ->
  (2 * kappa ^+ 2)^-1 <= dgpr_sv hZ hZ heZ hk Y.
Proof.
move=> [hs hp ht [N [[hNs hNp hNt] hKS]]].
have hf : is_symmetric_endomorphism dotZ (hom_as_linear N).
  by move=> x y; rewrite !hom_as_linearE.
have [u [lam hu]] := symmetric_orthonormal_eigenbasis hZ hf heZ.
have hub := eigenbasis_basis hu; have huo := eigenbasis_orthonormal hu.
have hue i : N (u i) = lam i *: u i.
  by rewrite -hom_as_linearE (eigenbasis_eigenvalue hu).
have hlam i : 0 <= lam i.
  have := hNp (u i).
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
have hsum : \sum_i lam i = 1.
  rewrite -hNt (hsys_traceE N hub huo); apply: eq_bigr => i _.
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
case: (arg_maxP lam (isT : xpredT ord0)) => i0 _ hmax.
have hhalf j : j != i0 -> lam j <= 2^-1.
  move=> hj; have h1 := hsum; rewrite (bigD1 i0) //= (bigD1 j) //= in h1.
  have hrest : 0 <= \sum_(i | (i != i0) && (i != j)) lam i.
    by apply: sumr_ge0 => i _.
  have h2 : lam j + lam j <= 1.
    rewrite -h1 addrA; apply: le_trans (_ : lam j + lam j <= lam i0 + lam j) _.
      by rewrite lerD2r; exact: hmax.
    by rewrite lerDl.
  by rewrite -[2^-1]mul1r ler_pdivlMr // mulr_natr mulr2n.
pose f (j : 'I_n) := u (lift i0 j).
have hfo : orthonormal_family dotZ f.
  by move=> i j; rewrite /f huo (inj_eq (@lift_inj _ i0)).
have hfi : finite_independent f := orthonormal_independent hZ hfo.
pose W := @GrassmannSubspace R Z n (finite_span_subspace f)
  (ex_intro _ (finite_span_basis f) (finite_span_basisP hfi)).
apply: (@dgpr_sv_lower _ _ _ _ _ hZ hZ _ _ heZ n hk Y W) => w [c hwc] hw1.
have hw0 : dotZ w (u i0) = 0.
  rewrite hwc (dgpr_inner_suml hZ) big1 // => j _.
  by rewrite /f huo eq_sym (negbTE (neq_lift i0 j)) mulr0.
have hww : dotZ w w = 1 by rewrite -(inner_norm_sqr hZ) hw1 expr1n.
have hNw : dotZ (N w) w <= 2^-1.
  rewrite (inner_symmetric hZ) -[N w]hom_as_linearE.
  rewrite (dgpr_eigen_quadratic hZ hub huo (eigenbasis_eigenvalue hu)).
  have -> : (2^-1 : R) = 2^-1 * dotZ w w by rewrite hww mulr1.
  rewrite (orthonormal_parseval hZ huo hub w) mulr_sumr.
  apply: ler_sum => i _.
  have [->|hi] := eqVneq i i0; first by rewrite hw0 expr2 !mulr0.
  by apply: ler_wpM2r; [exact: sqr_ge0 | exact: hhalf].
have hYw : (2 * kappa ^+ 2)^-1 <= dotZ (Y w) w.
  apply: le_trans (hKS w); rewrite hww invfM mulrC.
  apply: ler_wpM2l; first by rewrite invr_ge0 sqr_ge0.
  have e2 : 1 - 2^-1 = 2^-1 :> R by rewrite {1}(splitr 1) mul1r addrK.
  by rewrite -{1}e2; exact: lerB (lexx 1) hNw.
apply: le_trans hYw _; apply: le_trans (inner_cauchy_upper hZ _ _) _.
by rewrite hw1 mulr1.
Qed.

(** Source for [hsys_sv_one_le_trace]: Kolasiński (2026), proof of 2.8,
    last paragraph: the largest eigenvalue lambda of a symmetric X with
    X w • w >= 0 is at most trace X, and sigma_1(X) = ||X|| <= lambda by
    2.1 ([hsys_sv_one]), since |X(w)|^2 = sum_i lambda_i^2 (w • u_i)^2 <=
    lambda^2 |w|^2 for an orthonormal eigenbasis u (Federer 1.7.3). *)
Lemma hsys_sv_one_le_trace (h1 : (0 < 1 <= n.+1)%N) (Y : Hom Z Z) :
  hsys_symmetric Y -> hsys_nonnegative Y ->
  dgpr_sv hZ hZ heZ h1 Y <= hsys_trace Y.
Proof.
move=> hs hp; have [u [lam hu]] := hsys_symmetric_eigenbasis hs.
have hub := eigenbasis_basis hu; have huo := eigenbasis_orthonormal hu.
have hue i : Y (u i) = lam i *: u i.
  by rewrite -hom_as_linearE (eigenbasis_eigenvalue hu).
have hlam i : 0 <= lam i.
  have := hp (u i).
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
have htr : hsys_trace Y = \sum_i lam i.
  rewrite (hsys_traceE Y hub huo); apply: eq_bigr => i _.
  by rewrite hue (dgpr_innerZl hZ) (orthonormal_diagonal huo) mulr1.
case: (arg_maxP lam (isT : xpredT ord0)) => i0 _ hmax.
have hl0 : 0 <= lam i0 := hlam i0.
have hYw w : NZ (Y w) <= lam i0 * NZ w.
  rewrite -(ler_pXn2r (isT : (0 < 2)%N)) ?nnegrE ?mulr_ge0 //;
    try exact: inner_norm_nonnegative.
  rewrite exprMn !(inner_norm_sqr hZ) (orthonormal_parseval hZ huo hub).
  rewrite (orthonormal_parseval hZ huo hub w) mulr_sumr; apply: ler_sum => i _.
  rewrite hs hue (dgpr_innerZr hZ) exprMn; apply: ler_wpM2r.
    exact: sqr_ge0.
  by apply: lerXn2r; rewrite ?nnegrE //; exact: hmax.
rewrite hsys_sv_one htr.
apply: (le_trans (@linear_operator_norm_least _ _ _ _ _ hZ hZ _ _ heZ
  (hom_as_linear Y) _ hl0 _)).
  by move=> w; rewrite hom_as_linearE; exact: hYw.
rewrite (bigD1 i0) //= lerDl; exact: sumr_ge0.
Qed.
(** Source for [hsys_Psi_properties]: Kolasiński (2026), 2.8 (lem:K),
    2.8(1): each X in Psi_kappa is symmetric, X w • w >= 0, trace X = 1,
    sigma_1(X) <= 1 and sigma_n(X) >= (2 kappa^2)^(-1). The hypothesis
    n^(n/2) <= kappa is not needed for these properties. *)
Theorem hsys_Psi_properties (kappa : R) (h1 : (0 < 1 <= n.+1)%N)
    (hk : (0 < n <= n.+1)%N) (Y : Hom Z Z) :
  hsys_Psi kappa Y ->
  [/\ hsys_symmetric Y, hsys_nonnegative Y, hsys_trace Y = 1,
    dgpr_sv hZ hZ heZ h1 Y <= 1 &
    (2 * kappa ^+ 2)^-1 <= dgpr_sv hZ hZ heZ hk Y].
Proof.
have hn : (0 < n)%N by case/andP: hk.
move=> hY; have hP := hsys_Psi_admissible hn hY.
have [hs hp ht _] := hP; split=> //.
  by rewrite -ht; exact: hsys_sv_one_le_trace.
exact: hsys_admissible_sv.
Qed.

(** Source for [hsys_Psi_dgpr_hypotheses]: Kolasiński (2026), 2.8 (lem:K),
    in the form of the hypotheses on K of the record
    [dgpr_main_hypotheses] of DPGPR: Psi_kappa is non-empty, compact and
    convex, sigma_n >= (2 kappa^2)^(-1) and |X| <= 1 on Psi_kappa, for
    n^(n/2) <= kappa. Thus lambda = (2 kappa^2)^(-1) and Lambda = 1. *)
Theorem hsys_Psi_dgpr_hypotheses (kappa : R) (hk : (0 < n <= n.+1)%N) :
  Num.sqrt n%:R ^+ n <= kappa ->
  [/\ exists Y, hsys_Psi kappa Y, compact (hsys_Psi kappa),
    is_inner_convex (hsys_Psi kappa),
    forall Y, hsys_Psi kappa Y ->
      (2 * kappa ^+ 2)^-1 <= dgpr_sv hZ hZ heZ hk Y &
    forall Y, hsys_Psi kappa Y -> NH Y <= 1].
Proof.
have hn : (0 < n)%N by case/andP: hk.
move=> hkappa; split.
- exact: hsys_Psi_nonempty.
- exact: hsys_Psi_compact.
- exact: hsys_Psi_convex.
- by move=> Y hY; apply: hsys_admissible_sv; exact: hsys_Psi_admissible hY.
- by move=> Y; exact: hsys_Psi_hom_norm.
Qed.

End DistortionSet.
