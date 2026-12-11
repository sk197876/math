(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 2.8 (lem:K), second paragraph: the properties of Y(A) for
    0 < |A|^n <= kappa |J(A)|, and the projections P_(R nu). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP InnerProductLaws Adjoint
  AdjointUP HomInner EuclideanLinearMaps LinearBasis OrthonormalFamilies
  OrthonormalParseval EuclideanStiefelInnerSplitting TraceDefinition
  SymmetricEndomorphisms FiniteBasisComparison
  OrthonormalCapacityExtension OrthogonalInjectionSpaces InnerNormalization
  InfiniteSequence CoefficientCoordinates.
From Federer Require Import GrassmannSubspaces GrassmannHomogeneousSpace
  OrthogonalMaps Annihilator InnerNormInequalities Bilinear
  EuclideanHomInnerCharts ModuleQuotient InnerFiniteSynthesis.
From DPGPR Require Import DgprHomNorms DgprOrthonormalCoordinates.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts HsysHadamard.
From Kolasinski2026 Require Import HsysAdmissible.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DistortionImage.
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

(** Source for [hsys_adjointP]: Kolasiński (2026), 2.1, the adjoint A^* of
    A in Hom(R^n, R^(n+1)): v • A^*(z) = A(v) • z; Federer 1.7.4
    ([inner_adjointP]). *)
Lemma hsys_adjointP (A : Hom X Z) x y :
  dotX x (hsys_adjoint A y) = dotZ (A x) y.
Proof.
rewrite /hsys_adjoint hom_of_linearE.
by rewrite (inner_adjointP hX hZ heX (hom_as_linear A)) hom_as_linearE.
Qed.

(** Source for [hsys_YE]: Kolasiński (2026), 2.1, Y(A) = |A|^(-2) A o A^*,
    so that Y(A)x • y = |A|^(-2) A^*(x) • A^*(y). *)
Lemma hsys_YE (A : Hom X Z) x y :
  dotZ (hsys_Y A x) y =
  (hsys_hom_norm A ^+ 2)^-1 * dotX (hsys_adjoint A x) (hsys_adjoint A y).
Proof.
by rewrite /hsys_Y hom_scaleE hom_compE (dgpr_innerZl hZ) hsys_adjointP.
Qed.

(** Source for [hsys_Y_symmetric]: Kolasiński (2026), proof of 2.8, second
    paragraph: Y(A) is symmetric. *)
Lemma hsys_Y_symmetric (A : Hom X Z) : hsys_symmetric (hsys_Y A).
Proof.
move=> x y; rewrite [RHS](inner_symmetric hZ) !hsys_YE.
by rewrite (inner_symmetric hX (hsys_adjoint A y)).
Qed.

(** Source for [hsys_Y_nonnegative]: Kolasiński (2026), proof of 2.8,
    second paragraph: Y(A)w • w >= 0 for w in R^(n+1). *)
Lemma hsys_Y_nonnegative (A : Hom X Z) : hsys_nonnegative (hsys_Y A).
Proof.
move=> w; rewrite hsys_YE; apply: mulr_ge0; last exact: (inner_nonnegative hX).
by rewrite invr_ge0 sqr_ge0.
Qed.

(** Source for [hsys_Y_trace]: Kolasiński (2026), proof of 2.8, second
    paragraph: trace Y(A) = |A|^(-2) trace(A o A^* ) = 1, using
    |A^*| = |A| of DPGPR ([dgpr_hom_norm_adjoint]). *)
Lemma hsys_Y_trace (A : Hom X Z) : A != 0 -> hsys_trace (hsys_Y A) = 1.
Proof.
move=> hA; have ho := @euclidean_coordinate_orthonormal_family R n.+1.
rewrite (hsys_traceE (hsys_Y A) heZ ho).
under eq_bigr do rewrite hsys_YE.
rewrite -mulr_sumr.
rewrite -(dgpr_hom_norm_sqr hZ hX heZ (hsys_adjoint A) heZ ho).
rewrite /hsys_adjoint (dgpr_hom_norm_adjoint hX hZ heX heZ A) -hsys_hom_normE.
by rewrite mulVf // sqrf_eq0 inner_norm_eq0.
Qed.

(** Source for [hsys_line_projection]: Kolasiński (2026), 2.1, the
    orthogonal projection P_(R nu) onto R nu, P_(R nu)(x) = (x • nu) nu,
    written as Allard's rank-one map (x |-> x • nu) . nu of 2.1
    ([dgpr_rank_one]). *)
Definition hsys_line_projection (nu : Z) : Hom Z Z :=
  dgpr_rank_one (hom_of_linear (inner_coordinate hZ nu)) nu.

(** Source for [hsys_line_projectionE]: Kolasiński (2026), 2.1, P_(R
    nu)(x) = (x • nu) nu. *)
Lemma hsys_line_projectionE nu w :
  hsys_line_projection nu w = dotZ w nu *: nu.
Proof.
by rewrite /hsys_line_projection dgpr_rank_oneE hom_of_linearE
  inner_coordinateE.
Qed.

(** Source for [hsys_line_projection_admissible]: Kolasiński (2026), proof
    of 2.8, second paragraph: P_(R nu) is admissible for |nu| = 1; its
    trace is |nu|^2 by Federer 1.7.5. *)
Lemma hsys_line_projection_admissible nu :
  dotZ nu nu = 1 -> hsys_admissible (hsys_line_projection nu).
Proof.
move=> hnu; split.
- move=> x y; rewrite !hsys_line_projectionE (dgpr_innerZl hZ).
  rewrite (dgpr_innerZr hZ).
  by rewrite mulrC (inner_symmetric hZ nu y).
- move=> w; rewrite hsys_line_projectionE (dgpr_innerZl hZ).
  by rewrite (inner_symmetric hZ nu w) -expr2 sqr_ge0.
have ho := @euclidean_coordinate_orthonormal_family R n.+1.
rewrite (hsys_traceE _ heZ ho) -hnu (orthonormal_parseval hZ ho heZ nu).
apply: eq_bigr => i _; rewrite hsys_line_projectionE (dgpr_innerZl hZ).
by rewrite (inner_symmetric hZ nu) expr2.
Qed.

(** Source for [hsys_line_projection_quadratic]: Kolasiński (2026), proof
    of 2.8, second paragraph: P_(R nu)(w) • w = (w • nu)^2. *)
Lemma hsys_line_projection_quadratic nu w :
  dotZ (hsys_line_projection nu w) w = dotZ w nu ^+ 2.
Proof.
by rewrite hsys_line_projectionE (dgpr_innerZl hZ) (inner_symmetric hZ nu w)
  expr2.
Qed.

(** Source for [hsys_Y_condition_KS]: Kolasiński (2026), proof of 2.8,
    second paragraph: if 0 < |A|^n <= kappa |J(A)|, then 2.8(2) holds for
    X = Y(A) and N = P_(R nu). Following the text: dim im A = n (A is
    univalent by 2.5(2)); nu in (im A)^perp with |nu| = 1; P = P_(im A),
    Federer 1.7.4 ([grassmann_projection]); s = |J(A)| |A|^(1-n); for
    z = A(v) in im A, |z| >= s |v| by 2.5(2) and |A^*(z)| |v| >= A^*(z) •
    v = |z|^2, hence |A^*(z)| >= s |z|; A^*(nu) = 0, s |A|^(-1) >=
    kappa^(-1) and |P(w)|^2 = |w|^2 - (w • nu)^2, so that Y(A)w • w =
    |A|^(-2) |A^*(P(w))|^2 >= kappa^(-2) (|w|^2 - (w • nu)^2). *)
Lemma hsys_Y_condition_KS (kappa : R) (A : Hom X Z) : (0 < n)%N ->
  0 < hsys_hom_norm A ^+ n -> hsys_hom_norm A ^+ n <= kappa * NZ (hsys_J A) ->
  exists nu : Z, dotZ nu nu = 1 /\
    hsys_condition_KS kappa (hsys_Y A) (hsys_line_projection nu).
Proof.
move=> hn hpos hk.
have ha0 : 0 <= hsys_hom_norm A := inner_norm_nonnegative _ _.
have ha : 0 < hsys_hom_norm A.
  rewrite lt0r ha0 andbT; apply: contraTneq hpos => ->.
  by rewrite expr0n eqn0Ngt hn /= ltxx.
have hA : A != 0.
  by rewrite -(inner_norm_eq0 (@euclidean_hom_inner_productP R n n.+1)) gt_eqF.
have hJ0 : 0 <= NZ (hsys_J A) := inner_norm_nonnegative _ _.
have hkJ : 0 < kappa * NZ (hsys_J A) := lt_le_trans hpos hk.
have hJ : 0 < NZ (hsys_J A).
  rewrite lt0r hJ0 andbT; apply: contraTneq hkJ => ->.
  by rewrite mulr0 ltxx.
have hk0 : 0 < kappa by rewrite pmulr_lgt0 in hkJ.
have hinj : injective (hom_as_linear A).
  move=> x y hxy; apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hX).
  have h1 := hsys_hadamard_smallest_mul A (x - y).
  rewrite -hom_as_linearE linearB /= hxy subrr inner_norm0 mul0r in h1.
  rewrite pmulr_rle0 // in h1.
  by rewrite eq_le h1 inner_norm_nonnegative.
pose W := linear_image_grassmann heX hinj.
have hWE y : grassmann_val W y <-> exists v, A v = y.
  by split=> [[v <-]|[v <-]]; exists v; rewrite hom_as_linearE.
have [f [hf hfW]] := grassmann_orthogonal_frame hX hZ heX W.
have hb := @euclidean_coordinate_orthonormal_family R n.
pose b i := f (@coordinate_basis R n i).
have hbo : orthonormal_family dotZ b := orthogonal_map_orthonormal hf hb.
have hbW i : grassmann_val W (b i).
  by apply/hfW; exists (@coordinate_basis R n i).
have [nu [hnu hnub]] := orthonormal_capacity_next_vector hZ
  (finite_basis_independent heZ) hbo (ltnSn n).
have hnuW y : grassmann_val W y -> dotZ y nu = 0.
  move=> /hfW [u <-]; rewrite (basis_vector_expansion heX u) linear_sum.
  under eq_bigr do rewrite linearZ.
  rewrite (dgpr_inner_suml hZ) big1 // => i _.
  by rewrite (inner_symmetric hZ) hnub mulr0.
pose P := grassmann_projection hX hZ heX W.
have [hP1 hP2] := grassmann_projectionP hX hZ heX W.
have hu := orthonormal_snoc hZ hbo hnu hnub.
have hub := orthonormal_family_full_basis hZ heZ hu.
have hexp x : x = \sum_i dotZ x (ordinal_snoc b nu i) *: ordinal_snoc b nu i.
  have h := @inner_finite_synthesis_coordinates R Z dotZ hZ n.+1 _ hub hu x.
  rewrite /inner_finite_synthesis in h; rewrite -[LHS]h.
  by apply: eq_bigr => i _; rewrite inner_coordinateE.
have hPw w : w - P w = dotZ w nu *: nu.
  rewrite {1}(hexp (w - P w)) big_ord_recr /= big1 ?add0r => [|i _].
    rewrite ordinal_snoc_last.
    by rewrite (bilBl (inner_bilinear hZ)) (hnuW _ (hP1 w)) subr0.
  by rewrite ordinal_snoc_before hP2 ?hbW // scale0r.
have hPnu w : dotZ (P w) nu = 0 := hnuW _ (hP1 w).
have hPn w : NZ (P w) ^+ 2 = NZ w ^+ 2 - dotZ w nu ^+ 2.
  apply/eqP; rewrite eq_sym subr_eq !(inner_norm_sqr hZ); apply/eqP.
  have -> : dotZ w w =
      dotZ (P w + dotZ w nu *: nu) (P w + dotZ w nu *: nu).
    by rewrite -hPw addrC subrK.
  rewrite (bilDl (inner_bilinear hZ)) !(bilDr (inner_bilinear hZ)).
  rewrite !(dgpr_innerZl hZ) !(dgpr_innerZr hZ) hPnu.
  rewrite (inner_symmetric hZ nu (P w)) hPnu hnu.
  by rewrite !mulr0 mulr1 !add0r addr0 expr2.
have hAnu : hsys_adjoint A nu = 0.
  apply/eqP; rewrite -(inner_self_eq0 hX) hsys_adjointP; apply/eqP.
  by apply: hnuW; apply/hWE; eexists.
pose s := NZ (hsys_J A) * (hsys_hom_norm A ^+ n.-1)^-1.
have hs0 : 0 < s by rewrite divr_gt0 // exprn_gt0.
have hs z : grassmann_val W z -> s * NZ z <= NX (hsys_adjoint A z).
  move=> /hWE [v <-].
  have h1 := hsys_hadamard_smallest v hA; rewrite -/s in h1.
  have h2 : NZ (A v) ^+ 2 <= NX (hsys_adjoint A (A v)) * NX v.
    rewrite (inner_norm_sqr hZ) -hsys_adjointP (inner_symmetric hX).
    exact: inner_cauchy_upper.
  have [hv0|hv] := eqVneq (NX v) 0.
    move/eqP: hv0; rewrite inner_norm_eq0 => /eqP ->.
    by rewrite -hom_as_linearE linear0 inner_norm0 mulr0 inner_norm_nonnegative.
  have hvp : 0 < NX v by rewrite lt0r hv inner_norm_nonnegative.
  rewrite -(ler_pM2r hvp) mulrAC; apply: le_trans h2.
  rewrite expr2 mulrC; apply: ler_wpM2l => //; exact: inner_norm_nonnegative.
have hsk : kappa^-1 <= s / hsys_hom_norm A.
  rewrite /s -mulrA -invfM -exprSr prednK //.
  by rewrite ler_pdivlMr ?exprn_gt0 // mulrC ler_pdivrMr // mulrC.
exists nu; split=> // w.
rewrite hsys_line_projection_quadratic -!(inner_norm_sqr hZ) -hPn.
have hAw : hsys_adjoint A w = hsys_adjoint A (P w).
  rewrite -{1}(subrK (P w) w) hPw -hom_as_linearE linearD linearZZ.
  by rewrite !hom_as_linearE hAnu scaler0 add0r.
rewrite hsys_YE hAw -(inner_norm_sqr hX).
have hP0 : 0 <= NZ (P w) := inner_norm_nonnegative _ _.
apply: (@le_trans _ _ ((s / hsys_hom_norm A) ^+ 2 * NZ (P w) ^+ 2)).
  apply: ler_wpM2r; first exact: sqr_ge0.
  rewrite -exprVn; apply: lerXn2r => //; rewrite nnegrE ?invr_ge0.
    exact: ltW.
  by rewrite divr_ge0 // ltW.
rewrite expr_div_n mulrAC mulrC; apply: ler_wpM2l.
  by rewrite invr_ge0 sqr_ge0.
rewrite -exprMn; apply: lerXn2r; last exact: hs (hP1 w).
  by rewrite nnegrE mulr_ge0 // ltW.
by rewrite nnegrE inner_norm_nonnegative.
Qed.

End DistortionImage.
