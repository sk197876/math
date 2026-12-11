(** Federer (1969), 5.2.11, pp. 548-549, and 5.2.13, p. 551: the
    partial derivatives D_i E of the elementary solution E of 5.2.11,
    p. 548, as kernels R^m ~ {0} -> Hom(R^k, R^k). The column
    D_i E(.)(v_l) is of class infinity on R^m ~ {0} and positively
    homogeneous of degree 1-m if m > 1 (5.2.11, p. 548). The iterated
    partial derivatives of x |-> E(x)(y) of order at most n are bounded on
    S^(m-1) by kappa |y|, with kappa depending only on m, k, n, c and M
    (5.2.13, p. 551, first lines of the proof). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct CoordinateProjection InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates LinearBasis RealNormUP
  NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormPartialDerivative NormIteratedDirectionalUP NormIteratedDirectionalLaws
  SphereIntegralOpenClass SphereIntegralParametric RealPower
  EssentialHomogeneityUP SymmetricForms SymmetricOperatorNorm
  EuclideanHomInnerCharts EllipticSystemForms EllipticSymbolOperator
  EllipticSymbolProfile EllipticSymbolInverse EllipticKernelProfile
  EllipticKernelH LaplacianOperator CoordinatePartials
  EuclideanCoordinateHom EllipticElementarySolution EllipticSolutionLaws
  UniformKernelBound InnerNormInequalities GradientKernelConvolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticGradientColumns.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation N := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation vb := (@coordinate_basis R k).
Local Notation W := (laplacian_words m (elliptic_solution_order m)).

(** Source for [elliptic_gradient_column]: the iterated partial
    derivative D_(i_1) ... D_(i_r) [E(.)(v_l)] of Federer 5.2.11,
    p. 548, with E associated with A; the columns of D_i E are the
    maps for s = (i). *)
Definition elliptic_gradient_column (A : S_m H R^o 2) (l : 'I_k)
    (s : seq 'I_m) : X -> Y :=
  coordinate_partials NY (fun z => elliptic_solution A z (vb l)) s.

(** Source for [elliptic_gradient_kernel]: the partial derivative
    D_i E : R^m ~ {0} -> Hom(R^k, R^k) of the elementary solution,
    Federer 5.2.11, p. 549, given by its columns D_i E(.)(v_l). *)
Definition elliptic_gradient_kernel (A : S_m H R^o 2) (i : 'I_m)
    (w : X) : Hom Y Y :=
  gradient_kernel_hom (fun l => elliptic_gradient_column A l [:: i] w).

Let basis_inner (l l' : 'I_k) :
  dotY (vb l) (vb l') = if l' == l then 1 else 0.
Proof. by rewrite euclidean_inner_basis /coordinate_basis ffunE. Qed.

Let basis_sum (G : 'I_k -> Y) (l : 'I_k) :
  \sum_(l0 < k) dotY (vb l) (vb l0) *: G l0 = G l.
Proof.
rewrite (bigD1 l) //= big1 => [|l0 hl0].
  by rewrite basis_inner eqxx scale1r addr0.
by rewrite basis_inner (negbTE hl0) scale0r.
Qed.

Let sum_bound (I : eqType) (s : seq I) (v : I -> Y) (a : R) :
  (forall i, i \in s -> NY (v i) <= a) ->
  NY (\sum_(i <- s) v i) <= (size s)%:R * a.
Proof.
elim: s=> [|x s ih] hv; first by rewrite big_nil inner_norm0 mul0r.
rewrite big_cons /= -add1n natrD mulrDl mul1r.
apply: le_trans (inner_norm_triangle hY _ _) (lerD (hv x (mem_head _ _)) _).
by apply: ih=> i hi; apply: hv; rewrite inE hi orbT.
Qed.

Let norm_sum_le (I : Type) (s : seq I) (v : I -> Y) :
  NY (\sum_(p <- s) v p) <= \sum_(p <- s) NY (v p).
Proof.
elim: s=> [|p s ih]; first by rewrite !big_nil inner_norm0.
rewrite !big_cons; apply: le_trans (inner_norm_triangle hY _ _) _.
exact: lerD.
Qed.

Fixpoint index_words (n : nat) : seq (seq 'I_m) :=
  if n is n'.+1 then [seq i :: s | i <- enum 'I_m, s <- index_words n']
  else [:: [::]].

Let index_words_size (s : seq 'I_m) : s \in index_words (size s).
Proof.
elim: s=> [|i s ih] /=; first by rewrite mem_seq1.
by apply/allpairsP; exists (i, s); split; rewrite ?mem_enum.
Qed.

Let index_words_upto (n : nat) : seq (seq 'I_m) :=
  flatten [seq index_words a | a <- iota 0 n.+1].

Let index_words_upto_mem (n : nat) (s : seq 'I_m) :
  (size s <= n)%N -> s \in index_words_upto n.
Proof.
move=> hs; apply/flattenP; exists (index_words (size s)) => //.
by apply/mapP; exists (size s); rewrite // mem_iota add0n ltnS.
Qed.

(** Source for [elliptic_gradient_kernelE]: Federer 5.2.11, p. 549:
    D_i E(w)(y) = D_i [E(.)(y)](w) for w <> 0, that is the map
    [elliptic_gradient_kernel] is the partial derivative D_i E. *)
Lemma elliptic_gradient_kernelE (A : S_m H R^o 2) (c : R) (i : 'I_m)
    (w : X) (y : Y) :
  is_strong_ellipticity_bound A c -> w != 0 ->
  elliptic_gradient_kernel A i w y =
    coordinate_partials NY (fun z => elliptic_solution A z y) [:: i] w.
Proof.
move=> hc hw.
rewrite /elliptic_gradient_kernel /gradient_kernel_hom coordinate_homE.
rewrite (elliptic_solution_partials hc y [:: i] hw) scaler_sumr.
apply: eq_bigr=> l _.
rewrite /elliptic_gradient_column (elliptic_solution_partials hc (vb l) _ hw).
rewrite (basis_sum (fun l0 => \sum_(w0 <- W) coordinate_partials NY
  (elliptic_kernel A (odd m) (vb l0)) ([:: i] ++ w0) w)).
by rewrite euclidean_inner_basis !scalerA mulrC.
Qed.

(** Source for [federer_5_2_13_solution_partials_bound]: Federer
    5.2.13, p. 551: for every n there is kappa, depending only on m, k,
    n, c and M, with
      |D_(i_1) ... D_(i_r) [E(.)(y)](u)| <= kappa |y|
    whenever r <= n, u in S^(m-1) and E is associated with A satisfying
    the strong ellipticity condition with c and ||A|| <= M. *)
Theorem federer_5_2_13_solution_partials_bound (c M : R) (n : nat) :
  0 < c -> exists kappa : R, 0 < kappa /\
    forall (A : S_m H R^o 2) (y : Y) (s : seq 'I_m) (u : X),
      is_strong_ellipticity_bound A c ->
      (symmetric_operator_norm GH.1 NS A <= M%:E)%E ->
      (size s <= n)%N -> N u = 1 ->
      NY (coordinate_partials NY (fun z => elliptic_solution A z y) s u) <=
        kappa * NY y.
Proof.
move=> hc.
pose n0 := (n + (elliptic_solution_order m).*2)%N.
pose ws := [seq (vb l, w) | l <- enum 'I_k, w <- index_words_upto n0].
have [K [hK hb]] := federer_5_2_13_kernel_bound_H_family M (odd m) ws hc.
pose a := `|(john_constant R m)^-1|.
exists (a * (k * size W)%:R * K + 1); split.
  apply: ltr_wpDl ltr01; apply: mulr_ge0 (ltW hK).
  exact: mulr_ge0 (normr_ge0 _) (ler0n _ _).
move=> A y s u hA hM hs hu.
have hu0 : u != 0 by rewrite -(inner_norm_gt0 hX) hu ltr01.
have hP (l : 'I_k) w : w \in W ->
    NY (coordinate_partials NY (elliptic_kernel A (odd m) (vb l)) (s ++ w) u)
      <= K.
  move=> hw.
  have hmem : (vb l, s ++ w) \in ws.
    apply/allpairsP; exists (l, s ++ w); split; rewrite ?mem_enum //.
    apply: index_words_upto_mem.
    by rewrite size_cat (laplacian_words_size hw) leq_add2r.
  have [z [hz hzK]] := hb A u hA hM hu _ hmem.
  have hd := (federer_5_2_11_solution_directional hA y s hu0).2 l w.
  by rewrite -(norm_iterated_directional_unique GY hz hd).
rewrite (elliptic_solution_partials hA y s hu0) inner_normZ.
have hS : NY (\sum_(l < k) dotY y (vb l) *:
    \sum_(w <- W) coordinate_partials NY (elliptic_kernel A (odd m) (vb l))
      (s ++ w) u) <= k%:R * (NY y * ((size W)%:R * K)).
  apply: le_trans (norm_sum_le _ _) _.
  have -> : k%:R * (NY y * ((size W)%:R * K)) =
      \sum_(l < k) (NY y * ((size W)%:R * K)).
    by rewrite sumr_const card_ord mulr_natl.
  apply: ler_sum=> l _; rewrite inner_normZ euclidean_inner_basis.
  apply: ler_pM; [exact: normr_ge0 | exact: inner_norm_nonnegative | |].
    exact: coordinate_le_norm.
  by apply: sum_bound=> w hw; exact: hP l w hw.
have hy : 0 <= NY y := inner_norm_nonnegative _ y.
apply: le_trans (ler_wpM2l (normr_ge0 _) hS) _.
rewrite /a natrM mulrDl mul1r.
set z := `|(john_constant R m)^-1|.
apply: (@le_trans _ _ (z * (k%:R * (size W)%:R) * K * NY y)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
by rewrite lerDl.
Qed.

(** Source for [elliptic_gradient_column_smooth]: Federer 5.2.11,
    p. 548, and 3.1.11, p. 221: the iterated partial derivatives of
    x |-> E(x)(v_l) are of class infinity on R^m ~ {0}. *)
Lemma elliptic_gradient_column_smooth (A : S_m H R^o 2) (c : R) (l : 'I_k)
    (s : seq 'I_m) :
  is_strong_ellipticity_bound A c ->
  norm_class_all_orders GX GY punctured (elliptic_gradient_column A l s).
Proof.
move=> hc; rewrite /elliptic_gradient_column.
apply: (coordinate_partials_smooth (U := punctured) (hNY := GY)).
exact: elliptic_solution_smooth hc (vb l).
Qed.

(** Source for [elliptic_gradient_column_partial]: Federer 3.1.11,
    p. 223: on R^m ~ {0} the partial derivative D_j of
    D_(i_1) ... D_(i_r) [E(.)(v_l)] is D_j D_(i_1) ... D_(i_r)
    [E(.)(v_l)]. *)
Lemma elliptic_gradient_column_partial (A : S_m H R^o 2) (c : R)
    (l : 'I_k) (s : seq 'I_m) (j : 'I_m) (w : X) :
  is_strong_ellipticity_bound A c -> w != 0 ->
  has_norm_partial_derivative NY (elliptic_gradient_column A l s) w j
    (elliptic_gradient_column A l (j :: s) w).
Proof.
move=> hc hw.
exact: (open_class_partial_smooth j
  (elliptic_gradient_column_smooth l s hc)).2 w hw.
Qed.

(** Source for [elliptic_gradient_column_homogeneous]: Federer
    5.2.11, p. 548: D E(t x) = t^(1-m) D E(x) for x <> 0, 0 < t and
    m > 1. *)
Lemma elliptic_gradient_column_homogeneous (A : S_m H R^o 2) (c : R)
    (l : 'I_k) (i : 'I_m) :
  is_strong_ellipticity_bound A c -> (1 < m)%N ->
  kernel_positively_homogeneous (1 - m%:R)
    (elliptic_gradient_column A l [:: i]).
Proof.
move=> hc hm x t hx ht.
have hms : (2 < m + size [:: i])%N by rewrite addn1 ltnS.
rewrite /elliptic_gradient_column.
rewrite (federer_5_2_11_solution_partials_homogeneous hc (vb l) hms hx ht).
congr (real_power _ _ *: _); rewrite /= mulr1n; lra.
Qed.

End EllipticGradientColumns.
