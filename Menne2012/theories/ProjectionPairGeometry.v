(** Menne (2010), 3.14, p. 389, and Menne (2012), 2.6 and Lemma 5.7,
    pp. 9 and 28: the pair of orthogonal projections p : R^{m+k} → R^m and
    q : R^{m+k} → R^k with T = im p^* and p ∘ q^* = 0
    ([menne_3_14_projections]). Every z ∈ R^{m+k} equals
    p^*(p(z)) + q^*(q(z)); hence T(z) = p^*(p(z)), |T(z)| = |p(z)|,
    |z − T(z)| = |q(z)| and |z|^2 = |p(z)|^2 + |q(z)|^2, and the cylinder
    C(T, a, r, h) consists of the z with |p(z − a)| ≤ r and
    |q(z − a)| ≤ h, as in Menne (2012), 2.6. The decomposition uses that the
    orthogonal map (x, y) ↦ p^*(x) + q^*(y) of R^m × R^k into R^{m+k} is
    onto, by the dimension count of Federer 1.1.2 and 1.3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerProductUP InnerProductLaws Bilinear InnerMetric InnerNorm Hom AdjointUP OrthogonalMaps
  EuclideanBlockCoordinates EuclideanBlockProjection EuclideanLinearMaps
  EuclideanRectangularAdjoint EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectionPairGeometry.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation ip := (@euclidean_inner_product R (m + k)).
Local Notation ipm := (@euclidean_inner_product R m).
Local Notation ipk := (@euclidean_inner_product R k).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation bE := (inner_bilinear P).
Local Notation bm := (inner_bilinear (@euclidean_inner_productP R m)).
Local Notation bk := (inner_bilinear (@euclidean_inner_productP R k)).
Local Notation split := (@euclidean_block_split R m k).

Variables (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Variables (pis : Hom (R_n R m) E) (sigmas : Hom (R_n R k) E).
Local Notation Tm := (set_val T : Hom E E).
Hypothesis pis_orth : is_orthogonal_map ipm ip (hom_as_linear pis).
Hypothesis pis_adj : is_adjoint ipm ip (hom_as_linear pis) (hom_as_linear p).
Hypothesis sigmas_orth : is_orthogonal_map ipk ip (hom_as_linear sigmas).
Hypothesis sigmas_adj : is_adjoint ipk ip (hom_as_linear sigmas) (hom_as_linear q).
Hypothesis T_range : forall z, Tm z = z <-> range pis z.
Hypothesis p_sigmas : forall y, p (sigmas y) = 0.

Local Lemma pisK x : p (pis x) = x.
Proof.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (inner_left_separates (@euclidean_inner_productP R m))=> y.
rewrite (bilBl bm) euclidean_inner_symmetric.
by rewrite (pis_adj y (pis x)) (pis_orth y x) euclidean_inner_symmetric subrr.
Qed.

Local Lemma sigmasK y : q (sigmas y) = y.
Proof.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (inner_left_separates (@euclidean_inner_productP R k))=> z.
rewrite (bilBl bk) euclidean_inner_symmetric.
by rewrite (sigmas_adj z (sigmas y)) (sigmas_orth z y) euclidean_inner_symmetric subrr.
Qed.

Local Lemma pis_sigmas_orth x y : ip (pis x) (sigmas y) = 0.
Proof. by rewrite -(pis_adj x (sigmas y)) /= p_sigmas (bil0r bm). Qed.

Local Lemma sigmas_pis_orth y x : ip (sigmas y) (pis x) = 0.
Proof. by rewrite euclidean_inner_symmetric pis_sigmas_orth. Qed.

Local Lemma q_pis x : q (pis x) = 0.
Proof.
apply: (inner_left_separates (@euclidean_inner_productP R k))=> y.
rewrite euclidean_inner_symmetric (sigmas_adj y (pis x)) /=.
by rewrite euclidean_inner_symmetric pis_sigmas_orth.
Qed.

Local Definition frame_join (z : E) : E := pis (split z).1 + sigmas (split z).2.

Local Lemma split_linear a (x y : E) : split (a *: x + y) = a *: split x + split y.
Proof. by congr (_, _); apply/ffunP=> i; rewrite /euclidean_block_split !ffunE. Qed.

Local Lemma frame_join_linear : linear frame_join.
Proof.
move=> a x y; rewrite /frame_join split_linear /= !linearP.
by rewrite scalerDr -!addrA; congr (_ + _); rewrite addrCA.
Qed.

Local Definition frame_hom : Hom E E := HomMap (asboolT frame_join_linear).

Local Lemma frame_join_orthogonal : is_orthogonal_map ip ip (hom_as_linear frame_hom).
Proof.
move=> x y; rewrite !hom_as_linearE /= /frame_join.
rewrite (bilDl bE) !(bilDr bE) pis_orth sigmas_orth pis_sigmas_orth sigmas_pis_orth.
by rewrite addr0 add0r (euclidean_block_split_inner x y).
Qed.

(** Source for [menne_projection_pair_decomposition]: Menne (2010),
    3.14, p. 389: z = p^*(p(z)) + q^*(q(z)) for z ∈ R^{m+k}. Supporting
    lemma. *)
Lemma menne_projection_pair_decomposition z : z = pis (p z) + sigmas (q z).
Proof.
have injective_J : injective (hom_as_linear frame_hom).
  exact: (orthogonal_map_injective P P frame_join_orthogonal).
have [x hx] := euclidean_injective_surjective injective_J z.
move: hx; rewrite hom_as_linearE /= /frame_join=> <-.
by rewrite !linearD /= pisK sigmasK p_sigmas q_pis !linear0 addr0 add0r.
Qed.

Local Lemma T_pis x : Tm (pis x) = pis x.
Proof. by apply/T_range; exists x. Qed.

Local Lemma T_sigmas y : Tm (sigmas y) = 0.
Proof.
have hT := projection_grassmannP T.
have [x _ wx] : range pis (Tm (sigmas y)).
  by apply/T_range; exact: (orthogonal_projector_idempotent hT).
apply/eqP; rewrite -euclidean_inner_eq0.
by rewrite (allard_2_3_1 hT) -wx pis_sigmas_orth.
Qed.

(** Source for [menne_projection_pair_T]: Menne (2010), 3.14, p. 389:
    T(z) = p^*(p(z)) and z − T(z) = q^*(q(z)). Supporting lemma. *)
Lemma menne_projection_pair_T z : Tm z = pis (p z) /\ z - Tm z = sigmas (q z).
Proof.
have hz := menne_projection_pair_decomposition z.
have hTz : Tm z = pis (p z) by rewrite {1}hz linearD /= T_pis T_sigmas addr0.
by split=> //; rewrite hTz {1}hz addrAC subrr add0r.
Qed.

Local Lemma norm_pis x : N (pis x) = Nm x.
Proof.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
by rewrite inner_norm_sqr pis_orth.
Qed.

Local Lemma norm_sigmas y : N (sigmas y) = Nk y.
Proof.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
by rewrite inner_norm_sqr sigmas_orth.
Qed.

(** Source for [menne_projection_pair_norms]: Menne (2010), 3.14,
    p. 389: |T(z)| = |p(z)|, |z − T(z)| = |q(z)| and
    |z|^2 = |p(z)|^2 + |q(z)|^2. Supporting lemma. *)
Lemma menne_projection_pair_norms z :
  [/\ N (Tm z) = Nm (p z), N (z - Tm z) = Nk (q z) & N z ^+ 2 = Nm (p z) ^+ 2 + Nk (q z) ^+ 2].
Proof.
have [hT hperp] := menne_projection_pair_T z.
split; first by rewrite hT norm_pis.
  by rewrite hperp norm_sigmas.
rewrite {1}(menne_projection_pair_decomposition z) !inner_norm_sqr.
rewrite (bilDl bE) !(bilDr bE) pis_orth sigmas_orth pis_sigmas_orth sigmas_pis_orth.
by rewrite addr0 add0r.
Qed.

End ProjectionPairGeometry.

Section ProjectionPairConsequences.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Variables (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
Hypothesis projections : menne_3_14_projections T p q.

(** Source for [menne_projection_norms]: Menne (2010), 3.14, p. 389, and
    Menne (2012), 2.6, p. 9: |T(z)| = |p(z)|, |z − T(z)| = |q(z)| and
    |z|^2 = |p(z)|^2 + |q(z)|^2 for z ∈ R^{m+k}. Supporting lemma. *)
Lemma menne_projection_norms z :
  [/\ N (Tm z) = Nm (p z), N (z - Tm z) = Nk (q z) & N z ^+ 2 = Nm (p z) ^+ 2 + Nk (q z) ^+ 2].
Proof.
have [pis [sigmas [[pis_orth pis_adj] [sigmas_orth sigmas_adj] T_range p_sigmas]]] :=
  projections.
exact: menne_projection_pair_norms pis_orth pis_adj sigmas_orth sigmas_adj T_range p_sigmas z.
Qed.

(** Source for [menne_projection_adjoint]: Menne (2012), 2.6, p. 9: some
    p^* : R^m → R^{m+k} satisfies p(p^*(x)) = x, T(p^*(x)) = p^*(x) and
    |p^*(x)| = |x| for x ∈ R^m. Supporting lemma. *)
Lemma menne_projection_adjoint :
  exists pis : Hom (R_n R m) E,
    forall x, [/\ p (pis x) = x, Tm (pis x) = pis x & N (pis x) = Nm x].
Proof.
have [pis [sigmas [[pis_orth pis_adj] [sigmas_orth sigmas_adj] T_range p_sigmas]]] :=
  projections.
exists pis=> x; split.
- exact: (@pisK R m k p pis pis_orth pis_adj x).
- by apply/T_range; exists x.
- exact: (@norm_pis R m k pis pis_orth x).
Qed.

(** Source for [menne_projection_contract]: |p(z)| ≤ |z| and
    |q(z)| ≤ |z| for z ∈ R^{m+k}. Supporting lemma. *)
Lemma menne_projection_contract z : Nm (p z) <= N z /\ Nk (q z) <= N z.
Proof.
have [_ _ hz] := menne_projection_norms z.
have hp := inner_norm_nonnegative (@euclidean_inner_productP R m) (p z).
have hq := inner_norm_nonnegative (@euclidean_inner_productP R k) (q z).
have hN := inner_norm_nonnegative P z.
split; rewrite -(ler_pXn2r (_ : (0 < 2)%N)) ?nnegrE // hz.
- by rewrite lerDl sqr_ge0.
- by rewrite lerDr sqr_ge0.
Qed.

(** Source for [menne_projection_orthogonal]: Menne (2012), 2.6, p. 9,
    and Federer 1.7.4, p. 30: p ∈ O*(m + k, m) and T = p^* ∘ p.
    Supporting lemma. *)
Lemma menne_projection_orthogonal :
  euclidean_orthogonal_projections R (m + k) m p /\
  hom_comp (euclidean_rectangular_adjoint p) p = Tm.
Proof.
have [pis [sigmas [[pis_orth pis_adj] [sigmas_orth sigmas_adj] T_range p_sigmas]]] :=
  projections.
split; first by exists (hom_as_linear pis).
apply: hom_ext=> z; rewrite hom_compE.
have [-> _] := @menne_projection_pair_T R m k T p q pis sigmas pis_orth pis_adj sigmas_orth
  sigmas_adj T_range p_sigmas z.
have adjoint w y : euclidean_inner_product y (euclidean_rectangular_adjoint p w) =
    euclidean_inner_product y (pis w).
  rewrite euclidean_rectangular_adjoint_pairing euclidean_inner_symmetric.
  by rewrite (pis_adj w y) euclidean_inner_symmetric.
apply/eqP; rewrite -subr_eq0; apply/eqP; apply: (inner_right_separates P)=> y.
by rewrite (bilBr (inner_bilinear P)) adjoint subrr.
Qed.

(** Source for [menne_cylinder_projections]: Menne (2012), 2.6, p. 9:
    C(T, a, r, h) is the set of z with |p(z − a)| ≤ r and |q(z − a)| ≤ h.
    Supporting lemma. *)
Lemma menne_cylinder_projections (a z : X) (r : R) (h : \bar R) :
  menne_cylinder T a r h z <-> Nm (p (z - a)) <= r /\ ((Nk (q (z - a)))%:E <= h)%E.
Proof.
have [hT hperp _] := menne_projection_norms (z - a).
by rewrite /menne_cylinder /= hT hperp.
Qed.

End ProjectionPairConsequences.
