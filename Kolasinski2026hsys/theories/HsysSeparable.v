(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    2.2 (mr:separable): for k, N there are g_1, g_2, … ∈ C^1_c(R^k, R^N)
    such that each g ∈ C^1_c(R^k, R^N) is the limit of a subsequence of
    g_1, g_2, … in the norm sup im(|g| + |Dg|) of 2.1.

    The proof follows the manuscript. For j ∈ ℕ the compact metric space
    B(0, j) × {1, …, (k+1)N} (Federer 2.2.10 and 1.7.1 for the product
    and the closed ball) has a countable base, and the space of
    continuous real functions on it, with the supremum norm, is
    separable: Dunford and Schwartz [DS58, V.8.4], which is Federer
    2.5.20, p. 114 ([compact_metric_function_space_separable]). The map
    sending g onto the function whose values at (y, 1), …, (y, (k+1)N)
    are the coordinates of g(y), Dg(y)(e_1), …, Dg(y)(e_k) embeds the
    subspace C^1_c ∩ {g : spt g ⊆ B(0, j)} linearly, with continuous
    inverse; by [DS58, I.6.12] ([metric_subset_separable]) the image has
    a countable dense subset. The union over j is countable. The points
    (y, i) are pairs of R^k × R, and the function is
    Σ_m max {0, 1 - |t - m|} c_m(y), whose value at (y, m) is the m-th
    coordinate c_m(y). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring lra.
From Stdlib Require Cantor.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  NormMetricScaleContinuity RealMetricBackground GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates InnerNorm InnerProductUP
  HilbertFormCompactness HomInner EuclideanHomInnerCharts
  EuclideanStiefelInnerSplitting NormClassOneUP MetricClosedBalls
  MetricProductBackground MetricSubsetBackground CompactMetricSubset
  MetricSubsetSeparability CompactSupportFunctionUP CompactFunctionSpaceUP
  CompactFunctionSpaceLaws CompactFunctionSpace CompactFunctionSeparability
  VectorDaniellHypotheses.
From DPGPR Require Import DgprHomNorms.
From Kolasinski2026 Require Import HsysPushCutoffs HsysC1c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RealTools.
Variable R : realType.

(** Source for [hsys_sum_sq_le]: Σ a_c^2 <= (Σ |a_c|)^2 for finitely
    many reals a_c; supporting the comparison of the norms of 2.1 with
    coordinates (Federer 1.7.1, 1.7.9). *)
Lemma hsys_sum_sq_le (I : finType) (a : I -> R) :
  \sum_c a c ^+ 2 <= (\sum_c `|a c|) ^+ 2.
Proof.
rewrite expr2 mulr_suml; apply: ler_sum => c _.
rewrite mulr_sumr (bigD1 c) //= -real_normK ?num_real // expr2.
by rewrite lerDl sumr_ge0 // => d _; rewrite mulr_ge0.
Qed.

(** Source for [hsys_norm_le_sum]: if 0 <= x and x^2 = Σ a_c^2, then
    x <= Σ |a_c|. Supporting lemma for 2.2. *)
Lemma hsys_norm_le_sum (x : R) (I : finType) (a : I -> R) :
  0 <= x -> x ^+ 2 = \sum_c a c ^+ 2 -> x <= \sum_c `|a c|.
Proof.
move=> hx he; rewrite -(ler_pXn2r (isT : (0 < 2)%N)) ?nnegrE //.
  by rewrite he; exact: hsys_sum_sq_le.
by rewrite sumr_ge0.
Qed.

(** Source for [hsys_bump]: proof of 2.2, the continuous function
    t |-> max {0, 1 - |t - (m + 1)|} on R, equal to 1 at m + 1 and to 0
    at every other positive integer. *)
Definition hsys_bump (m : nat) (t : R) : R := Num.max 0 (1 - `|t - m.+1%:R|).

(** Source for [hsys_bump_nat]: proof of 2.2: the value of the bump of m
    at the integer m' + 1 is 1 if m = m', and 0 otherwise. *)
Lemma hsys_bump_nat (m m' : nat) : hsys_bump m m'.+1%:R = (m == m')%:R.
Proof.
rewrite /hsys_bump; have [->|hne] := eqVneq m m'.
  by rewrite subrr normr0 subr0 max_r ?ler01.
apply/max_idPl; rewrite subr_le0.
move: hne; rewrite neq_ltn => /orP [hlt|hlt].
  have h : m.+1%:R + 1 <= m'.+1%:R :> R by rewrite natr1 ler_nat ltnS.
  by apply: le_trans (ler_norm _); lra.
have h : m'.+1%:R + 1 <= m.+1%:R :> R by rewrite natr1 ler_nat ltnS.
by rewrite -normrN; apply: le_trans (ler_norm _); lra.
Qed.

(** Source for [hsys_bump_lipschitz]: proof of 2.2: the bump is
    Lipschitzian with constant 1. *)
Lemma hsys_bump_lipschitz (m : nat) (s t : R) :
  `|hsys_bump m s - hsys_bump m t| <= `|s - t|.
Proof.
have key (x y : R) :
    `|Num.max 0 (1 - x) - Num.max 0 (1 - y)| <= `|x - y|.
  case: (lerP 0 (1 - x)) => hx; case: (lerP 0 (1 - y)) => hy.
  - have -> : 1 - x - (1 - y) = y - x by ring.
    by rewrite distrC.
  - rewrite subr0 ger0_norm //.
    by apply: le_trans (_ : y - x <= _); [lra | rewrite distrC ler_norm].
  - rewrite sub0r normrN ger0_norm //.
    by apply: le_trans (_ : x - y <= _); [lra | rewrite ler_norm].
  - by rewrite subrr normr0.
rewrite /hsys_bump; apply: le_trans (key _ _) _.
by have := ler_dist_dist (s - m.+1%:R) (t - m.+1%:R);
  rewrite opprB addrA subrK.
Qed.

(** Source for [hsys_continuous_sum]: a finite sum of continuous real
    functions is continuous. Supporting lemma for 2.2. *)
Lemma hsys_continuous_sum (T : topologicalType) (I : finType)
    (F : I -> T -> R^o) :
  (forall c, continuous (F c)) ->
  continuous (fun p => \sum_c F c p : R^o).
Proof.
move=> hF.
suff h : forall s : seq I, continuous (fun p => \sum_(c <- s) F c p
    : R^o) by exact: h.
elim=> [|c s ih].
  by under eq_fun do rewrite big_nil; exact: cst_continuous.
under eq_fun do rewrite big_cons.
by move=> p; exact: (continuousD (hF c p) (ih p)).
Qed.

End RealTools.

Section Coordinates.
Variable R : realType.
Variables k N : nat.
Local Notation Y := (R_n R k).
Local Notation W := (R_n R N).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hW := (@euclidean_inner_productP R N).
Local Notation heY := (@coordinate_basisP R k).
Local Notation eY := (@coordinate_basis R k).
Local Notation NY := (inner_norm hY).
Local Notation NW := (inner_norm hW).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hNW := (inner_norm_real_norm hW).
Local Notation BH := (hom_inner_productP hY hW heY).
Local Notation NH := (hom_norm hY hW heY).
Local Notation hNH := (inner_norm_real_norm BH).
Local Notation NTY := (real_norm_metric_space hNY).
Local Notation NTW := (real_norm_metric_space hNW).
Local Notation NTH := (real_norm_metric_space hNH).
Local Notation RL := (real_line_metric R).
Local Notation I := ('I_N + 'I_k * 'I_N)%type.

(** Source for [hsys_coordinate]: proof of 2.2, the (k+1)N coordinates
    of g(y), Dg(y)(e_1), …, Dg(y)(e_k) with respect to the standard
    basis of R^N, indexed by the finite set I of cardinality (k+1)N
    ([hsys_coordinate_card]). *)
Definition hsys_coordinate (g : Y -> W) (Dg : Y -> Hom Y W) (y : Y)
    (c : I) : R :=
  match c with
  | inl j => g y j
  | inr ij => Dg y (eY ij.1) ij.2
  end.

(** Source for [hsys_sep_hom_subE]: Federer 1.1.1, p. 9: the difference of
    linear maps is computed pointwise. *)
Lemma hsys_sep_hom_subE (A A' : Hom Y W) y : (A - A') y = A y - A' y.
Proof. by []. Qed.

(** Source for [hsys_coordinate_card]: proof of 2.2: there are (k+1)N
    coordinates. *)
Lemma hsys_coordinate_card : #|{: I}| = (k.+1 * N)%N.
Proof. by rewrite card_sum card_prod !card_ord mulSn. Qed.

(** Source for [hsys_coordinate_sub]: the coordinates of g - g' are the
    differences of those of g and g'. *)
Lemma hsys_coordinate_sub (g g' : Y -> W) (Dg Dg' : Y -> Hom Y W) y c :
  hsys_coordinate (fun y => g y - g' y) (fun y => Dg y - Dg' y) y c =
  hsys_coordinate g Dg y c - hsys_coordinate g' Dg' y c.
Proof.
case: c => [j|[i j]]; first by rewrite /= !ffunE.
by rewrite /hsys_coordinate hsys_sep_hom_subE !ffunE.
Qed.

(** Source for [hsys_norm_coordinates]: Federer 1.7.1, p. 28, and
    1.7.9, p. 35: |g(y)| + |Dg(y)| is at most the sum of the absolute
    values of the coordinates of g(y), Dg(y)(e_1), …, Dg(y)(e_k). *)
Lemma hsys_norm_coordinates (g : Y -> W) (Dg : Y -> Hom Y W) (y : Y) :
  NW (g y) + NH (Dg y) <= \sum_c `|hsys_coordinate g Dg y c|.
Proof.
have hw (w : W) : NW w <= \sum_j `|w j|.
  apply: hsys_norm_le_sum; first exact: inner_norm_nonnegative.
  by rewrite (inner_norm_sqr hW) /euclidean_inner_product;
    apply: eq_bigr => j _; rewrite expr2.
rewrite big_sumType /=; apply: lerD; first exact: hw.
rewrite -(pair_big xpredT xpredT (fun i j => `|Dg y (eY i) j|)) /=.
apply: le_trans (_ : NH (Dg y) <= \sum_i `|NW (Dg y (eY i))|) _.
  apply: hsys_norm_le_sum; first exact: inner_norm_nonnegative.
  rewrite (dgpr_hom_norm_sqr hY hW heY (Dg y) heY
    (@euclidean_coordinate_orthonormal_family R k)).
  by apply: eq_bigr => i _; rewrite -(inner_norm_sqr hW).
by apply: ler_sum => i _; rewrite ger0_norm ?inner_norm_nonnegative.
Qed.

(** Source for [hsys_coord_le_norm]: Federer 1.7.1, p. 28: a coordinate
    of w ∈ R^N is at most |w| in absolute value. *)
Lemma hsys_coord_le_norm (w : W) (j : 'I_N) : `|w j| <= NW w.
Proof.
rewrite -(ler_pXn2r (isT : (0 < 2)%N)) ?nnegrE ?inner_norm_nonnegative //.
rewrite (inner_norm_sqr hW) /euclidean_inner_product (bigD1 j) //=.
by rewrite -expr2 real_normK ?num_real // lerDl sumr_ge0 // => i _;
  rewrite -expr2 sqr_ge0.
Qed.

(** Source for [hsys_eval_le_hom_norm]: Federer 1.7.9, p. 35:
    |A(e_i)| <= |A| for A ∈ Hom(R^k, R^N). *)
Lemma hsys_eval_le_hom_norm (A : Hom Y W) (i : 'I_k) : NW (A (eY i)) <= NH A.
Proof.
rewrite -(ler_pXn2r (isT : (0 < 2)%N)) ?nnegrE ?inner_norm_nonnegative //.
rewrite (dgpr_hom_norm_sqr hY hW heY A heY
  (@euclidean_coordinate_orthonormal_family R k)) (bigD1 i) //=.
rewrite (inner_norm_sqr hW) lerDl sumr_ge0 // => i' _.
by rewrite -(inner_norm_sqr hW) sqr_ge0.
Qed.

(** Source for [hsys_code]: proof of 2.2: the function on R^k × R whose
    value at (y, m) for m ∈ {1, …, (k+1)N} is the m-th coordinate of
    g(y), Dg(y)(e_1), …, Dg(y)(e_k); the coordinates are ordered by
    [enum_rank]. *)
Definition hsys_code (g : Y -> W) (Dg : Y -> Hom Y W) (p : Y * R) : R :=
  \sum_(c : I) hsys_bump (enum_rank c) p.2 * hsys_coordinate g Dg p.1 c.

(** Source for [hsys_code_eval]: proof of 2.2: the value of the code of
    g at (y, m) is the m-th coordinate. *)
Lemma hsys_code_eval (g : Y -> W) (Dg : Y -> Hom Y W) (y : Y) (c : I) :
  hsys_code g Dg (y, (enum_rank c).+1%:R) = hsys_coordinate g Dg y c.
Proof.
rewrite /hsys_code (bigD1 c) //= hsys_bump_nat eqxx mul1r big1 ?addr0 //.
move=> d hd; rewrite hsys_bump_nat.
suff -> : (enum_rank d == enum_rank c :> nat) = false by rewrite mul0r.
by apply/negbTE; apply: contra hd => /eqP /val_inj /enum_rank_inj ->.
Qed.

(** Source for [hsys_code_sub]: the code of g - g' is the difference of
    the codes. *)
Lemma hsys_code_sub (g g' : Y -> W) (Dg Dg' : Y -> Hom Y W) p :
  hsys_code (fun y => g y - g' y) (fun y => Dg y - Dg' y) p =
  hsys_code g Dg p - hsys_code g' Dg' p.
Proof.
rewrite /hsys_code -sumrB; apply: eq_bigr => c _.
by rewrite hsys_coordinate_sub mulrBr.
Qed.

Local Notation P := (metric_product NTY RL).

(** Source for [hsys_product_fst_continuous]: Federer 2.2.10, p. 65:
    the projection of R^k × R onto R^k is continuous. *)
Lemma hsys_product_fst_continuous : continuous (fun p : P => (p.1 : NTY)).
Proof.
apply: (metric_fixed_lipschitz_continuous ler01) => p q.
by rewrite mul1r metric_product_distanceE le_max lexx.
Qed.

(** Source for [hsys_code_continuous]: proof of 2.2: for g ∈ C^1_c the
    code of g is continuous on R^k × R, since g, Dg, the coordinate
    functionals and the bumps are continuous. *)
Lemma hsys_code_continuous (g : Y -> W) (Dg : Y -> Hom Y W) :
  hsys_C1c g Dg -> continuous (hsys_code g Dg : P -> RL).
Proof.
move=> hg.
suff h : continuous (hsys_code g Dg : P -> R^o) by exact: h.
apply: hsys_continuous_sum => c.
have hcc : continuous (fun p : P => (hsys_coordinate g Dg p.1 c : RL)).
  case: c => [j|[i j]] /=.
    have hgj : continuous (fun w : NTW => (w j : RL)).
      apply: (metric_fixed_lipschitz_continuous ler01) => w w'.
      rewrite mul1r real_line_metric_distanceE real_norm_metric_distanceE.
      have -> : w j - w' j = (w - w') j by rewrite !ffunE.
      exact: hsys_coord_le_norm.
    have hc : continuous (((fun w : NTW => (w j : RL)) \o (g : NTY -> NTW))
        \o (fun p : P => (p.1 : NTY))).
      move=> p; apply: continuous_comp.
        exact: hsys_product_fst_continuous.
      by apply: continuous_comp; [exact: (hsys_C1c_continuous hg) | exact: hgj].
    exact: hc.
  have hAj : continuous (fun A : NTH => (A (eY i) j : RL)).
    apply: (metric_fixed_lipschitz_continuous ler01) => A A'.
    rewrite mul1r real_line_metric_distanceE real_norm_metric_distanceE.
    have -> : A (eY i) j - A' (eY i) j = (A - A') (eY i) j.
      by rewrite hsys_sep_hom_subE !ffunE.
    exact: le_trans (hsys_coord_le_norm _ j) (hsys_eval_le_hom_norm _ i).
  have hc : continuous (((fun A : NTH => (A (eY i) j : RL))
      \o (Dg : NTY -> NTH)) \o (fun p : P => (p.1 : NTY))).
    move=> p; apply: continuous_comp.
      exact: hsys_product_fst_continuous.
    apply: continuous_comp; last exact: hAj.
    exact: (hsys_C1c_differential_continuous hg).
  exact: hc.
have hb : continuous (fun p : P => (hsys_bump (enum_rank c) p.2 : RL)).
  apply: (metric_fixed_lipschitz_continuous ler01) => p q.
  rewrite mul1r metric_product_distanceE !real_line_metric_distanceE.
  apply: le_trans (hsys_bump_lipschitz _ _ _) _.
  by rewrite le_max lexx orbT.
by move=> p; apply: continuousM; [exact: hb | exact: hcc].
Qed.

(** Source for [hsys_code_domain]: proof of 2.2, the compact metric
    space B(0, j) × {1, …, (k+1)N}, as a subset of R^k × R with the
    metric of Federer 2.2.10, p. 65. *)
Definition hsys_code_domain (j : nat) : set P :=
  [set y : NTY | NY y <= j%:R] `*`
    [set ((enum_rank c).+1%:R : RL) | c in [set: I]].

(** Source for [hsys_code_domain_compact]: proof of 2.2: B(0, j) is
    compact (Federer 1.7.1, p. 28) and {1, …, (k+1)N} is finite, hence
    the product is compact. *)
Lemma hsys_code_domain_compact (j : nat) : compact (hsys_code_domain j).
Proof.
change (@compact (NTY * RL)%type (hsys_code_domain j)).
apply: compact_setX; first exact: hsys_ball_compact.
exact/finite_compact/finite_image/finite_finset.
Qed.

(** Source for [hsys_ball_closed]: Federer 2.2.9, p. 65: the closed
    ball B(0, r) of R^k is closed. *)
Lemma hsys_ball_closed (r : R) : closed [set y : NTY | NY y <= r].
Proof.
have -> : [set y : NTY | NY y <= r] = [set y : NTY | mdist (0 : NTY) y <= r].
  apply/seteqP; split=> y /=;
    by rewrite real_norm_metric_distanceE sub0r (real_seminorm_negate hNY.1).
exact: metric_closed_ball_closed.
Qed.

(** Source for [hsys_C1c_ball_maps]: proof of 2.2, the subspace
    C^1_c(R^k, R^N) ∩ {g : spt g ⊆ B(0, j)}, as a set of pairs (g, Dg). *)
Definition hsys_C1c_ball_maps (j : nat) :
    set ((Y -> W) * (Y -> Hom Y W)) :=
  [set gd | hsys_C1c gd.1 gd.2 /\
    closure [set y : NTY | gd.1 y <> 0] `<=` [set y : NTY | NY y <= j%:R]].

(** Source for [hsys_code_bound]: proof of 2.2: the inverse of the
    embedding g |-> code of g is continuous; precisely, for g, h in the
    subspace of [hsys_C1c_ball_maps], sup im(|g - h| + |Dg - Dh|) is at
    most (k+1)N times the supremum of |code of g - code of h| over
    B(0, j) × {1, …, (k+1)N}. *)
Lemma hsys_code_bound (j : nat) (g h : Y -> W) (Dg Dh : Y -> Hom Y W)
    (c : R) :
  hsys_C1c_ball_maps j (g, Dg) -> hsys_C1c_ball_maps j (h, Dh) -> 0 <= c ->
  (forall p, hsys_code_domain j p ->
    `|hsys_code g Dg p - hsys_code h Dh p| <= c) ->
  hsys_C1c_norm (fun y => g y - h y) (fun y => Dg y - Dh y) <=
    #|{: I}|%:R * c.
Proof.
move=> [/= hg hgj] [/= hh hhj] hc hcode.
apply: hsys_C1c_norm_le => y.
case: (lerP (NY y) j%:R) => hy.
  apply: le_trans (hsys_norm_coordinates (fun y => g y - h y)
    (fun y => Dg y - Dh y) y) _.
  apply: le_trans (_ : \sum_(c' : I) c <= _); last first.
    by rewrite sumr_const mulr_natl.
  apply: ler_sum => c' _.
  rewrite -(hsys_code_eval (fun y => g y - h y)) hsys_code_sub.
  by apply: hcode; split=> //=; exists c'.
have hout (f : Y -> W) (Df : Y -> Hom Y W) : hsys_C1c f Df ->
    closure [set y : NTY | f y <> 0] `<=` [set y : NTY | NY y <= j%:R] ->
    f y = 0 /\ Df y = 0.
  move=> hf hfj; have hny : ~ closure [set y : NTY | f y <> 0] y.
    by move=> /hfj /=; rewrite leNgt hy.
  split; last exact: hsys_C1c_differential_zero hf y hny.
  by apply: contrapT => hfy; apply: hny; apply: subset_closure.
have [-> ->] := hout g Dg hg hgj; have [-> ->] := hout h Dh hh hhj.
have h0H : NH 0 = 0 := real_seminorm_zero hNH.1.
by rewrite !subrr (real_seminorm_zero hNW.1) h0H addr0 mulr_ge0 ?ler0n.
Qed.

Local Notation KY j :=
  [the metricType R of metric_subset (hsys_code_domain j)].

(** Source for [hsys_C1c_ball_maps_separable]: proof of 2.2: the
    subspace C^1_c(R^k, R^N) ∩ {g : spt g ⊆ B(0, j)} has a countable
    dense subset. The space of continuous real functions on the compact
    metric space B(0, j) × {1, …, (k+1)N} is separable by [DS58, V.8.4]
    (Federer 2.5.20, p. 114); the image of the subspace under the
    embedding has a countable dense subset by [DS58, I.6.12]; and the
    inverse of the embedding is continuous by [hsys_code_bound]. *)
Lemma hsys_C1c_ball_maps_separable (j : nat) :
  exists D : set ((Y -> W) * (Y -> Hom Y W)),
    [/\ countable D, D `<=` hsys_C1c_ball_maps j &
      forall gd, hsys_C1c_ball_maps j gd -> forall e, 0 < e ->
        exists2 gd', D gd' &
          hsys_C1c_norm (fun y => gd'.1 y - gd.1 y)
            (fun y => gd'.2 y - gd.2 y) < e].
Proof.
have hKY : compact (@setT (KY j)).
  exact: (@compact_metric_subset_whole R P (hsys_code_domain j)
    (@hsys_code_domain_compact j)).
pose ev := @compact_function_evaluate R (KY j).
have hE : is_compact_function_space ev.
  exact: compact_function_space_specification.
pose ME := real_norm_metric_space (compact_function_norm_laws hE).
have [D0 [hD0c hD0d]] := compact_metric_function_space_separable hE hKY.
pose code (gd : (Y -> W) * (Y -> Hom Y W)) : KY j -> R :=
  fun z => hsys_code gd.1 gd.2 (val z).
have hcode gd : hsys_C1c gd.1 gd.2 ->
    exists v : compact_function_space R (KY j), ev v = code gd.
  move=> hg; apply: (compact_function_evaluation_surjective hE); split.
    have hc : continuous ((hsys_code gd.1 gd.2 : P -> RL)
        \o (fun z : KY j => (val z : P))).
      move=> z; apply: continuous_comp.
        exact: metric_subset_inclusion_continuous.
      exact: (hsys_code_continuous hg).
    exact: hc.
  exact: (@subclosed_compact (KY j) (real_function_support (code gd)) setT
    (@real_function_support_closed R (KY j) (code gd)) hKY (@subsetT _ _)).
pose A : set ME :=
  [set v | exists2 gd, hsys_C1c_ball_maps j gd & ev v = code gd].
have [H [hHc hHd]] := @metric_subset_separable R ME A
  (ex_intro _ D0 (conj hD0c hD0d)).
have hpick (a : metric_subset A) :
    exists2 gd, hsys_C1c_ball_maps j gd & ev (val a) = code gd.
  exact: (set_valP a).
pose pick a := projT1 (cid2 (hpick a)).
exists (pick @` H); split.
- exact: sub_countable (card_image_le _ _) hHc.
- by move=> _ [a _ <-]; exact: (projT2 (cid2 (hpick a))).1.
move=> gd hgd e he.
have [v hv] := hcode gd hgd.1.
have hAv : A v by exists gd.
pose z : metric_subset A := @exist ME (fun x => x \in A) v (mem_set hAv).
pose M := #|{: I}|%:R + 1 : R.
have hM : 0 < M by rewrite ltr_wpDl ?ler0n.
have he' : 0 < e / M by rewrite divr_gt0.
have hz : [set w | mdist z w < e / M] z by rewrite /= mdistxx.
have [w [hzw hw]] := hHd [set w | mdist z w < e / M]
  (ex_intro _ z hz) (metric_open_ball_open z (e / M)).
exists (pick w); first by exists w.
have [hpw hpe] := projT2 (cid2 (hpick w)).
have hb p : hsys_code_domain j p ->
    `|hsys_code (pick w).1 (pick w).2 p - hsys_code gd.1 gd.2 p| <=
      mdist z w.
  move=> hp; pose q : KY j := @exist P (fun x => x \in hsys_code_domain j) p
    (mem_set hp).
  have := compact_function_evaluation_bound hE (v - val w) q.
  rewrite (compact_function_evaluation_subtract hE) hv hpe distrC.
  by rewrite metric_subset_distanceE real_norm_metric_distanceE.
apply: le_lt_trans (hsys_code_bound hpw _ (mdist_ge0 _ _) hb) _.
  exact: hgd.
apply: le_lt_trans (_ : M * mdist z w < e).
  by rewrite ler_wpM2r ?mdist_ge0 // lerDl.
by rewrite -ltr_pdivlMl // mulrC.
Qed.

(** Source for [hsys_countable_enumeration]: proof of 2.2: a countable
    set A of a type T is contained in the range of a sequence whose
    terms belong to A or equal a given t_0. *)
Lemma hsys_countable_enumeration (T : Type) (A : set T) (t0 : T) :
  countable A -> exists e : nat -> T,
    (forall n, A (e n) \/ e n = t0) /\ forall a, A a -> exists n, e n = a.
Proof.
move=> /countable_injP [f hf].
have hx n : exists t, ((exists a, A a /\ f a = n) -> A t /\ f t = n) /\
    (~ (exists a, A a /\ f a = n) -> t = t0).
  case: (pselect (exists a, A a /\ f a = n)) => [[a ha]|hn].
    by exists a; split=> // hn; exfalso; apply: hn; exists a.
  by exists t0; split=> // hm; exfalso; exact: hn hm.
have [e he] := choice hx.
exists e; split.
  move=> n; case: (pselect (exists a, A a /\ f a = n)) => [hn|hn].
    by left; exact: ((he n).1 hn).1.
  by right; exact: (he n).2 hn.
move=> a ha; exists (f a).
have [hea hef] := (he (f a)).1 (ex_intro _ a (conj ha erefl)).
by apply: hf; rewrite ?inE.
Qed.

(** Source for [hsys_C1c_separable]: Kolasiński (2026), 2.2
    (mr:separable), p. 7: there are g_1, g_2, … ∈ C^1_c(R^k, R^N) such
    that each g ∈ C^1_c(R^k, R^N) is the limit of a subsequence of
    g_1, g_2, … in the norm sup im(|g| + |Dg|). The countable dense
    subsets of [hsys_C1c_ball_maps_separable] for j ∈ ℕ are united; the
    union is enumerated with every member repeated infinitely often,
    which yields the subsequence. *)
Theorem hsys_C1c_separable :
  exists (G : nat -> Y -> W) (DG : nat -> Y -> Hom Y W),
    (forall i, hsys_C1c (G i) (DG i)) /\
    forall g Dg, hsys_C1c g Dg ->
      exists s : nat -> nat, (forall i, (s i < s i.+1)%N) /\
        forall e, 0 < e -> exists i0, forall i, (i0 <= i)%N ->
          hsys_C1c_norm (fun y => G (s i) y - g y)
            (fun y => DG (s i) y - Dg y) < e.
Proof.
have [Df hDf] := choice hsys_C1c_ball_maps_separable.
pose D := \bigcup_(j in [set: nat]) Df j.
have hDc : countable D.
  apply: bigcup_countable; first exact: countableP.
  by move=> j _; case: (hDf j).
pose zero := ((fun _ : Y => (0 : W)), (fun _ : Y => (0 : Hom Y W))).
have [en [hen1 hen2]] := hsys_countable_enumeration zero hDc.
pose G i := (en (Cantor.of_nat i).1).1.
pose DG i := (en (Cantor.of_nat i).1).2.
exists G, DG; split.
  move=> i; rewrite /G /DG; case: (hen1 (Cantor.of_nat i).1) => [|->].
    by move=> [j _ hj]; case: (hDf j) => _ hsub _; exact: (hsub _ hj).1.
  exact: hsys_C1c_zero.
move=> g Dg hg.
have [j hj] : exists j, hsys_C1c_ball_maps j (g, Dg).
  have [r [hr hrg]] := hsys_C1c_ball hg.
  exists (Num.bound r); split=> //=.
  apply: (hsys_closure_min (@hsys_ball_closed (Num.bound r)%:R)).
  move=> y /= hy; apply: ltW; apply: lt_trans (archi_boundP (ltW hr)).
  by rewrite ltNge; apply/negP => /hrg.
have happrox e : 0 < e -> forall L, exists i, (L <= i)%N /\
    hsys_C1c_norm (fun y => G i y - g y) (fun y => DG i y - Dg y) < e.
  move=> he L; have [_ _ hd] := hDf j.
  have [gd' hgd' hn] := hd _ hj e he.
  have [n hn'] := hen2 gd' (ex_intro2 _ _ j Logic.I hgd').
  exists (Cantor.to_nat (n, L)); split.
    apply: leq_trans (leq_addr n L) _.
    by apply/ssrnat.leP; exact: Cantor.to_nat_non_decreasing.
  by rewrite /G /DG Cantor.cancel_of_to /= hn'.
have hnx (Lm : nat * nat) : exists i, (Lm.1 <= i)%N /\
    hsys_C1c_norm (fun y => G i y - g y) (fun y => DG i y - Dg y) <
      (Lm.2.+1%:R)^-1.
  by apply: happrox; rewrite invr_gt0 ltr0n.
have [nx hnx'] := choice hnx.
pose s := fix s (m : nat) : nat :=
  match m with 0 => nx (0%N, 0%N) | m'.+1 => nx ((s m').+1, m) end.
exists s; split.
  by move=> i; exact: (hnx' ((s i).+1, i.+1)).1.
have hs m : hsys_C1c_norm (fun y => G (s m) y - g y)
    (fun y => DG (s m) y - Dg y) < (m.+1%:R)^-1.
  by case: m => [|m]; [exact: (hnx' (0%N, 0%N)).2 |
    exact: (hnx' ((s m).+1, m.+1)).2].
move=> e he; exists (Num.bound e^-1) => i hi.
apply: lt_trans (hs i) _.
rewrite -[e]invrK ltf_pV2 ?posrE ?invr_gt0 ?ltr0n //.
have hie : 0 <= e^-1 by rewrite invr_ge0 ltW.
apply: lt_le_trans (archi_boundP hie) _.
by rewrite ler_nat (leq_trans hi).
Qed.

End Coordinates.
