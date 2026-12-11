(** Federer (1969), 3.1.11, p. 223, as used in 5.2.15, pp. 554–558:
    the ordered coordinate partials D_s g of a map g of class k on an
    open subset U of R^m with values in an inner product space. The
    partial for a word s of length k is the value of D^k g on the
    coordinate vectors of s; it is unchanged by permutations of s;
    D_(i :: s) g = D_i (D_s g); and D_s (D_i g) = D_(s, i) g, where
    (s, i) appends i at the end. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialDirectional NormTaylorLineValues
  NormClassOneUP NormClassHigherUP NormRegularity NormHigherDifferentialUP
  NormHigherDifferential NormHigherDifferentialUnique
  NormHigherSymmetricFormUP NormHigherFormIteratedDirections
  NormIteratedDirectionalUP NormIteratedDirectionalLaws NormIteratedPartial
  ContinuousMultilinearSealed PartialFunctionUP
  PartialFunctionExtensionSealed SymmetricForms SymmetricAlgebra
  SymmetricFormExtension SymmetricFormWords CurrentMapDifferential
  RegularityStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityJetPartials.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X W NX NW GX GW).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X W NX NW GX GW).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X W NX NW GX GW).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X W NX NW GX GW).
Local Notation e := (@coordinate_basis R m).
Local Notation DIR U g s :=
  (has_norm_iterated_directional NW U g [seq e l | l <- s]).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_jet_actual]: Federer 3.1.11,
    pp. 218–220: for g of class k on U the field D^k g is the actual
    k-th differential at every point of U. *)
Lemma regularity_jet_actual (U : set X) (g : X -> W) k a :
  norm_class GX GW U g k -> U a ->
  has_norm_higher_differential NX ev ZN U g k a (regularity_jet hC U g k a).
Proof.
move=> [_ [G [hG _]]] ha.
have hGraph := (@norm_higher_differential_graph R X W NX NW GX GW Z ev ZN hZ
  U g k a (G a)).2 (hG a ha).
rewrite /regularity_jet (PartialFunctionExtension.laws _ hGraph).
exact: hG a ha.
Qed.

(** Source for [regularity_partial_value]: Federer 3.1.11, p. 223,
    the total representative of D_s g takes the value of the graph. *)
Lemma regularity_partial_value (U : set X) (g : X -> W) (s : seq 'I_m) a y :
  DIR U g s a y -> Dp U g s a = y.
Proof.
move=> h; rewrite /regularity_partial; apply: PartialFunctionExtension.laws.
exact: (norm_iterated_partial_graph GW U g s a y).2.
Qed.

(** Source for [regularity_partial_exists]: Federer 3.1.11, p. 223,
    for g of class k the partials D_s g with size s <= k exist at every
    point of U. *)
Lemma regularity_partial_exists (U : set X) (g : X -> W) k (s : seq 'I_m) a :
  (size s <= k)%N -> norm_class GX GW U g k -> U a ->
  exists y, DIR U g s a y.
Proof.
move=> hsk hg ha.
have hg' := norm_class_lower hsk hg.
have hz := regularity_jet_actual hg' ha.
have [phi hphi] := norm_higher_differential_form_exists GX GW hZ hz.
have hs : size [seq e l | l <- s] = size s by rewrite size_map.
have h := @norm_higher_form_iterated_directions R X W NX NW GX GW Z ev ZN hZ
  U g (size s) [seq e l | l <- s] a phi hs hphi.
by eexists; exact: h.
Qed.

(** Source for [regularity_partial_word]: Federer 3.1.11, p. 223,
    D_s g(a) is D^k g(a) evaluated on the coordinate vectors of the
    word s = (t_1, ..., t_k). *)
Lemma regularity_partial_word (U : set X) (g : X -> W) k
    (t : {ffun 'I_k -> 'I_m}) a :
  norm_class GX GW U g k -> U a ->
  Dp U g [seq t l | l <- enum 'I_k] a =
    ev k [ffun l => e (t l)] (regularity_jet hC U g k a).
Proof.
move=> hg ha.
have hz := regularity_jet_actual hg ha.
pose s := [seq t l | l <- enum 'I_k].
have hs : size s = k by rewrite size_map size_enum_ord.
have [phi hphi] := norm_higher_differential_form_exists GX GW hZ hz.
have hs' : size [seq e l | l <- s] = k by rewrite size_map.
have h := @norm_higher_form_iterated_directions R X W NX NW GX GW Z ev ZN hZ
  U g k [seq e l | l <- s] a phi hs' hphi.
rewrite (symmetric_word_permutation (permEl (perm_rev _))) in h.
rewrite (regularity_partial_value h) sform_homogeneousE sform_extensionE.
have hw : [seq e l | l <- s] = [tuple e (t l) | l < k] :> seq X.
  rewrite -[RHS]map_tnth_enum /s -map_comp; apply: eq_map => l /=.
  by rewrite tnth_mktuple.
rewrite hw sform_wordsE.
have [z [hz' hev]] := hphi.
rewrite (norm_higher_differential_unique GX GW hZ hz hz') hev.
congr (phi _); apply: eq_from_tnth => j.
by rewrite !tnth_mktuple ffunE.
Qed.

(** Source for [regularity_partial_first_graph]: Federer 3.1.11,
    p. 223, with 3.1.1, p. 209: if L = Dg(a), then D_i g(a) = L(e_i);
    the line through a in direction e_i stays in U near a. *)
Lemma regularity_partial_first_graph (U : set X) (g : X -> W) (i : 'I_m) a
    (L : Hom X W) :
  has_norm_differential NX NW U g a L -> DIR U g [:: i] a (L (e i)).
Proof.
move=> hL.
have [r [hr hD]] := norm_differential_interior hL.
exists g; split; first by move=> x z [_ ->].
split; last exact: (@norm_differential_directional_limit R X W NX NW GX GW
  U g a L hL (e i)).
have hN : 0 <= NX (e i) := real_seminorm_nonnegative GX.1 _.
have hN1 : 0 < NX (e i) + 1 by rewrite ltr_wpDl.
exists (r / (NX (e i) + 1)); split; first by rewrite divr_gt0.
move=> t ht; exists (g (a + t *: e i)); split=> //.
apply: hD; rewrite (real_seminorm_scale GX.1).
have h1 : `|t| * (NX (e i) + 1) < r by rewrite -ltr_pdivlMr.
apply: le_lt_trans h1; apply: ler_wpM2l; first exact: normr_ge0.
by rewrite lerDl.
Qed.

(** Source for [regularity_partial_first]: Federer 3.1.11, p. 223,
    D_i g(a) = Dg(a)(e_i). *)
Lemma regularity_partial_first (U : set X) (g : X -> W) (i : 'I_m) a
    (L : Hom X W) :
  has_norm_differential NX NW U g a L -> Dp U g [:: i] a = L (e i).
Proof.
by move=> hL; apply: regularity_partial_value;
  exact: regularity_partial_first_graph.
Qed.

(** Source for [regularity_partial_first_class]: Federer 3.1.11,
    p. 223, with 3.1.1, p. 210: for g of class k >= 1 every point of
    U has a differential L with D_i g(a) = L(e_i) for every i. *)
Lemma regularity_partial_first_class (U : set X) (g : X -> W) k a :
  (1 <= k)%N -> norm_class GX GW U g k -> U a ->
  exists L : Hom X W, has_norm_differential NX NW U g a L /\
    forall i, Dp U g [:: i] a = L (e i).
Proof.
move=> hk hg ha.
have [D hD] := (norm_class_firstP GX GW U g).1 (norm_class_lower hk hg).
have hL := norm_class_one_differential hD ha.
by exists (D a); split=> // i; exact: regularity_partial_first hL.
Qed.

(** Source for [regularity_partial_perm]: Federer 3.1.11, p. 223:
    for g of class k and a word s with size s <= k, the partial D_s g
    is unchanged by permutations of s, by symmetry of D^(size s) g. *)
Lemma regularity_partial_perm (U : set X) (g : X -> W) k (s t : seq 'I_m) a :
  (size s <= k)%N -> norm_class GX GW U g k -> U a -> perm_eq s t ->
  Dp U g s a = Dp U g t a.
Proof.
move=> hsk hg ha hst.
have hg' := norm_class_lower hsk hg.
have hz := regularity_jet_actual hg' ha.
have [phi hphi] := norm_higher_differential_form_exists GX GW hZ hz.
have hs : size [seq e l | l <- s] = size s by rewrite size_map.
have ht : size [seq e l | l <- t] = size s.
  by rewrite size_map (perm_size hst).
have h1 := @norm_higher_form_iterated_directions R X W NX NW GX GW Z ev ZN hZ
  U g (size s) [seq e l | l <- s] a phi hs hphi.
have h2 := @norm_higher_form_iterated_directions R X W NX NW GX GW Z ev ZN hZ
  U g (size s) [seq e l | l <- t] a phi ht hphi.
rewrite (regularity_partial_value h1) (regularity_partial_value h2).
have hp : perm_eq (rev [seq e l | l <- s]) (rev [seq e l | l <- t]).
  rewrite perm_rev perm_sym perm_rev perm_sym; exact: perm_map hst.
by rewrite (symmetric_word_permutation hp).
Qed.

(** Source for [regularity_partial_cons]: Federer 3.1.11, p. 223, the
    recursion D_(i, s) g = D_i (D_s g) on U for g of class size s + 1;
    the domain of D_s g is U. *)
Lemma regularity_partial_cons (U : set X) (g : X -> W) (s : seq 'I_m) i a :
  norm_class GX GW U g (size s).+1 -> U a ->
  Dp U g (i :: s) a = Dp U (Dp U g s) [:: i] a.
Proof.
move=> hg ha.
have [y hy] := @regularity_partial_exists U g (size s).+1 (i :: s) a
  (leqnn _) hg ha.
rewrite (regularity_partial_value hy); symmetry.
apply: regularity_partial_value.
move: hy => /= [g' [hg' hld]].
have [r [hr hline]] := hld.1.
exists (Dp U g s); split; first by move=> x z [_ ->].
apply: (norm_line_derivative_local_agreement hr _ _ hld).
  move=> t ht; have [z hz] := hline t ht.
  by rewrite (hg' _ _ hz) (regularity_partial_value hz).
exists r; split=> // t ht; have [z hz] := hline t ht.
exists (Dp U g s (a + t *: e i)); split=> //.
exact: norm_iterated_directional_domain hz.
Qed.

(** Source for [regularity_partial_rcons_graph]: Federer 3.1.11,
    p. 223: for g of class one the graphs of D_s (D_i g) and of
    D_(s, i) g coincide, by induction on s. *)
Lemma regularity_partial_rcons_graph (U : set X) (g : X -> W) (s : seq 'I_m)
    i :
  norm_class GX GW U g 1 -> forall x z,
    DIR U (Dp U g [:: i]) s x z <-> DIR U g (rcons s i) x z.
Proof.
move=> hg; elim: s => [|v s ih] x z.
  split.
    move=> [hx ->].
    have [y hy] := @regularity_partial_exists U g 1 [:: i] x (leqnn _) hg hx.
    by rewrite (regularity_partial_value hy).
  move=> h; split; first exact: norm_iterated_directional_domain h.
  by rewrite (regularity_partial_value h).
have he : DIR U (Dp U g [:: i]) s = DIR U g (rcons s i).
  by apply: funext => x'; apply: funext => z'; apply: propext; exact: ih.
by rewrite rcons_cons map_cons /= he.
Qed.

(** Source for [regularity_partial_rcons]: Federer 3.1.11, p. 223:
    D_s (D_i g) = D_(s, i) g on U for g of class size s + 1. *)
Lemma regularity_partial_rcons (U : set X) (g : X -> W) (s : seq 'I_m) i a :
  norm_class GX GW U g (size s).+1 -> U a ->
  Dp U (Dp U g [:: i]) s a = Dp U g (rcons s i) a.
Proof.
move=> hg ha.
have hsz : (size (rcons s i) <= (size s).+1)%N by rewrite size_rcons.
have [y hy] := @regularity_partial_exists U g (size s).+1 (rcons s i) a
  hsz hg ha.
have h1 := norm_class_lower (isT : (1 <= (size s).+1)%N) hg.
rewrite (regularity_partial_value hy); apply: regularity_partial_value.
exact: (@regularity_partial_rcons_graph U g s i h1 a y).2 hy.
Qed.
End RegularityJetPartials.

Section RegularityJetPartialsEuclidean.
Variables (R : realType) (m n : nat).
Local Notation X := (R_n R m).
Local Notation W := (R_n R n).
Local Notation hW := (@euclidean_inner_productP R n).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation GW := (inner_norm_real_norm hW).

(** Source for [regularity_partial_first_euclidean]: Federer 3.1.11,
    p. 223, with 3.1.1, p. 210: for g : U -> R^n of class k >= 1,
    D_i g(a) = Dg(a)(e_i) at every point a of U. *)
Lemma regularity_partial_first_euclidean (U : set X) (g : X -> W) k a
    (i : 'I_m) :
  (1 <= k)%N -> norm_class GX GW U g k -> U a ->
  regularity_partial hW U g [:: i] a =
    current_map_differential U g a (@coordinate_basis R m i).
Proof.
move=> hk hg ha.
have [D hD] := (norm_class_firstP GX GW U g).1 (norm_class_lower hk hg).
have hL := norm_class_one_differential hD ha.
rewrite (current_map_differential_unique hL).
exact: regularity_partial_first hL.
Qed.
End RegularityJetPartialsEuclidean.
