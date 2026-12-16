(** Kolasiński and Menne (2017), Lemma 3.1(3). The
    second fundamental form norm equals the operator norm
    of the relative projector differential composed with
    the tangent projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  EuclideanHomOperator FiniteCoordinates HomSpaceTopology NormFiniteLinearBound
  NormDifferentialUP NormOperatorNorm NormOperatorNormUP.
From KolasinskiMenne2017 Require Import SecondFormNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectionDerivativeNorm.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).

Lemma km_3_1_projector_derivative_norm (T : set X) (p : H) (D : Hom X H) (B : X->X->X)
    (hBound : norm_bounded_linear N ON (hom_comp D p)) :
  T 0 -> (forall r u v, T u -> T v -> T (r*:u+v)) ->
  (forall v, T (p v)) -> (forall v, T v -> p v = v) ->
  (forall v, N (p v)<=N v) -> (forall v, N (p v)^+2+N (v-p v)^+2 = N v^+2) ->
  (forall u v, T u -> T v -> B u v = B v u) ->
  (forall r u v w, T u -> T v -> T w -> B (r*:u+v) w = r*:B u w+B v w) ->
  (forall u v w, T u -> T v -> T w -> P (B u v) w = 0) ->
  (forall u v, T u -> T v -> B u v = D v u) ->
  (forall u v w, P (D (p u) v) w = P (B (p u) (p v)) w+P (B (p u) (p w)) v) ->
  km_3_1_second_form_norm T B = (norm_operator_norm GN GO hBound)%:E.
Proof.
move=> hZero hSpan hT hFix hP1 hPyth hSym hBlin hNB hEq hPair.
pose F := hom_comp D p.
pose d := norm_operator_norm GN GO hBound.
pose b := km_3_1_second_form_norm T B.
have hd := norm_operator_norm_specification GN GO hBound.
have hd0 : 0<=d := norm_operator_nonnegative hd.
have hHom (L : H) (v : X) := @hom_operator_norm_bound R X X P P hP hP n
  (@coordinate_basis R n) (@coordinate_basisP R n) L v.
have hUpper : (b<=d%:E)%E.
  apply: ge_ereal_sup=> c [->|[u [v [hu [hv [huN [hvN ->]]]]]]]; first by rewrite lee_fin.
  rewrite lee_fin hEq //.
  have he : F v = D v by rewrite /F hom_compE hFix.
  have hb := hHom (F v) u.
  have hb' := norm_operator_bound hd v.
  change (is_true (ON (F v)<=d*N v)) in hb'.
  by rewrite he huN mulr1 in hb; rewrite he hvN mulr1 in hb'; exact: le_trans hb hb'.
have hB0 : (0<=b)%E := km_3_1_second_form_norm_nonnegative T B.
have hBfin : b \is a fin_num by rewrite (ge0_fin_numE hB0); exact: le_lt_trans hUpper (ltry _).
pose C := fine b.
have hBE : b = C%:E := esym (fineK hBfin).
have hC0 : 0<=C by move: hB0; rewrite hBE lee_fin.
have hB := @km_3_1_second_form_norm_bound R n T B C hZero hSpan hSym hBlin
  (ltac:(by rewrite -hBE lexx)).
pose q v := v-p v.
have hPB u v w : P (F u v) w<=C*N u*N v*N w.
  change (is_true (P (D (p u) v) w<=C*N u*N v*N w)).
  rewrite hPair.
  have hpq a b0 c : P (B (p a) (p b0)) c = P (B (p a) (p b0)) (q c).
    by rewrite /q (bilBr (inner_bilinear hP)) (hNB _ _ _ (hT a) (hT b0) (hT c)) subr0.
  rewrite (hpq u v w) (hpq u w v).
  have hC1 := inner_cauchy_upper hP (B (p u) (p v)) (q w).
  have hC2 := inner_cauchy_upper hP (B (p u) (p w)) (q v).
  have hB1 := ler_wpM2r (inner_norm_nonnegative hP (q w)) (hB _ _ (hT u) (hT v)).
  have hB2 := ler_wpM2r (inner_norm_nonnegative hP (q v)) (hB _ _ (hT u) (hT w)).
  apply: le_trans (lerD (le_trans hC1 hB1) (le_trans hC2 hB2)) _.
  have he : C*(N (p u)*N (p v))*N (q w)+C*(N (p u)*N (p w))*N (q v) =
      (C*N (p u))*(N (p v)*N (q w)+N (q v)*N (p w)) by ring.
  rewrite he.
  have hCauchy := @km_3_1_two_block_cauchy R (N (p v)) (N (q v)) (N (p w)) (N (q w)) (N v) (N w)
    (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _)
    (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) (hPyth v) (hPyth w).
  have hc := ler_wpM2l (mulr_ge0 hC0 (inner_norm_nonnegative hP (p u))) hCauchy.
  have hTu := ler_wpM2l hC0 (hP1 u).
  have hTu' := ler_wpM2r (mulr_ge0 (inner_norm_nonnegative hP v) (inner_norm_nonnegative hP w)) hTu.
  by rewrite -(mulrA (C*N u) (N v) (N w)); exact: le_trans hc hTu'.
have hFBound u : ON (F u)<=C*N u.
  apply: (@hom_operator_norm_least R X X P P hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) (F u)).
  - by rewrite mulr_ge0 ?inner_norm_nonnegative.
  - move=> v; case: (eqVneq (F u v) 0)=> [->|hv].
    + rewrite inner_norm0.
      exact: mulr_ge0 (mulr_ge0 hC0 (inner_norm_nonnegative hP u)) (inner_norm_nonnegative hP v).
    + have hPos : 0<N (F u v) by rewrite inner_norm_gt0.
      have he := hPB u v (F u v).
      have hSquare : P (F u v) (F u v) = N (F u v) * N (F u v).
        by rewrite -expr2 (inner_norm_sqr hP).
      rewrite hSquare (ler_pM2r hPos) in he.
      exact he.
have hLower : d<=C := norm_operator_least hd hC0 hFBound.
have hLowerE : (d%:E <= b)%E by rewrite hBE lee_fin.
change (b = d%:E).
by apply/eqP; rewrite eq_le hUpper hLowerE.
Qed.
End ProjectionDerivativeNorm.
