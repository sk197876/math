(** Federer (1969), 5.2.11, pp. 547-548: the linear differential
    operator L with constant coefficients associated with Y,
      L f = S o D^2 f,
    where D^2 f(x)(e_i, e_k) = D_i D_k f(x) for f of class 2, and its
    values on the functions [x |-> G(xi(x)) y]: for G with successive
    derivatives G', G'' on R ~ {0}, xi in the first symmetric power of
    R^m (represented by u with xi(x) = x . u) and y in R^k,
      D_i D_k [(G o xi) y](x) = G''[xi(x)] xi_i xi_k y,
    (G'' continuous on R ~ {0} suffices for the class 2)
      L[(G o xi) y](x) = G''[xi(x)] S_xi(y),
      Lap(G o xi)(x) = G''[xi(x)] |xi|^2
    whenever x is not in ker xi. Here xi_i xi_k y is the value of
    (xi o xi / 2) y at (e_i, e_k), so the first display is Federer's
    D^2[(G o xi) y](x) = G''[xi(x)](xi o xi / 2) y. The relation
    [is_elliptic_operator_value U f g] states that f is of class 2 on
    the open set U and g(x) = L f(x) for x in U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormDifferentialUP NormDifferentialChain NormDifferentialLocal
  NormDifferentialLinear NormedCurveDerivativeUP NormPartialDerivative
  NormRegularity NormRegularityOperations NormRegularityBilinear
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP
  ScalarDerivativeSequence NormIteratedDirectionalUP NormOpenDomainLaws
  NormIteratedDirectionalLaws SphereIntegralRadialSmooth SymmetricForms
  EllipticSystemForms EllipticSymbolOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [punctured_limit_scale_vector]: Federer 2.9.22, p. 167:
    if u(t) tends to p, then u(t) y tends to p y. *)
Lemma punctured_limit_scale_vector (R : realType) (Y : lmodType R)
    (NY : Y -> R) (hNY : is_real_norm NY) (u : R -> R) (p : R) (y : Y) :
  punctured_norm_limit (fun t : R^o => `|t|) (u : R -> R^o) p ->
  punctured_norm_limit NY (fun t => u t *: y) (p *: y).
Proof.
move=> hu e he.
have hc : 0 < NY y + 1.
  by rewrite ltr_wpDl // (real_seminorm_nonnegative hNY.1).
have [d [hd hb]] := hu (e / (NY y + 1)) (divr_gt0 he hc).
exists d; split=> // t ht.
rewrite -scalerBl (real_seminorm_scale hNY.1).
have hb' := hb t ht.
have hn := real_seminorm_nonnegative hNY.1 y.
have hle : `|u t - p| * NY y <= `|u t - p| * (NY y + 1).
  by rewrite ler_wpM2l // lerDl ler01.
apply: le_lt_trans hle _.
by rewrite -ltr_pdivlMr.
Qed.

Section EllipticOperator.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Variable A : S_m H R^o 2.

(** Source for [is_elliptic_operator_value]: Federer 5.2.11, p. 547,
    the operator L f = S o D^2 f with constant coefficients, for f of
    class 2 on the open set U: g(x) = L f(x) for x in U, with
    D^2 f(x)(e_i, e_k) the iterated directional derivative
    D_(e_i, e_k) f(x) of 3.1.11, p. 223. The values of g off U are not
    specified. *)
Definition is_elliptic_operator_value (U : X -> Prop) (f g : X -> Y) :
    Prop :=
  norm_class hN hNY U f 2 /\
  forall x, U x -> exists p : 'I_m -> 'I_m -> Y,
    (forall i i', has_norm_iterated_directional NY U f [:: e i; e i'] x
      (p i i')) /\
    g x = elliptic_symbol_core A p.

(** Source for [elliptic_operator_value_unique]: Federer 5.2.11, p. 547.
    The value L f(x) is determined at every x in U. *)
Lemma elliptic_operator_value_unique (U : X -> Prop) (f g g' : X -> Y) :
  is_elliptic_operator_value U f g -> is_elliptic_operator_value U f g' ->
  forall x, U x -> g x = g' x.
Proof.
move=> [_ hg] [_ hg'] x hx.
have [p [hp ->]] := hg x hx; have [p' [hp' ->]] := hg' x hx.
congr elliptic_symbol_core; apply: funext=> i; apply: funext=> i'.
exact: (norm_iterated_directional_unique hNY (hp i i') (hp' i i')).
Qed.

(** Source for [iterated_partial_step]: Federer 3.1.11, p. 223, the
    recursion D_(e_i, nu) f = D_i D_nu f on an open domain U. *)
Lemma iterated_partial_step (W : lmodType R) (NW : W -> R)
    (hNW : is_real_norm NW) (U : X -> Prop) (f F : X -> W) (s : seq X)
    (i : 'I_m) (a : X) (y : W) :
  (forall x, U x -> has_norm_iterated_directional NW U f s x (F x)) ->
  norm_domain_interior N U a ->
  has_norm_partial_derivative NW F a i y ->
  has_norm_iterated_directional NW U f (e i :: s) a y.
Proof.
move=> hF [r [hr hBall]] hP.
exists F; split.
  move=> x z hz.
  have hx := norm_iterated_directional_domain hz.
  exact (norm_iterated_directional_unique hNW (hF x hx) hz).
split; last exact: hP.
exists r; split=> // t ht.
have hN1 : N (t *: e i) < r.
  rewrite (real_seminorm_scale hN.1).
  have -> : N (e i) = 1.
    apply: (inner_norm_value _ ler01).
    by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx expr1n.
  by rewrite mulr1.
by exists (F (a + t *: e i)); exact: hF _ (hBall _ hN1).
Qed.

(** Source for [elliptic_operator_of_partials]: Federer 5.2.11, p. 547.
    If f is of class 2 on the open set U, Df_k are its partial
    derivatives D_k f on U, and p(i, k)(x) = D_i Df_k(x), then
    L f(x) = S applied to p(., .)(x). *)
Lemma elliptic_operator_of_partials (U : X -> Prop) (f g : X -> Y)
    (Df : 'I_m -> X -> Y) (p : 'I_m -> 'I_m -> X -> Y) :
  norm_class hN hNY U f 2 ->
  (forall i x, U x -> has_norm_partial_derivative NY f x i (Df i x)) ->
  (forall i i' x, U x ->
    has_norm_partial_derivative NY (Df i') x i (p i i' x)) ->
  (forall x, U x -> g x = elliptic_symbol_core A (fun i i' => p i i' x)) ->
  is_elliptic_operator_value U f g.
Proof.
move=> hf hDf hp hg; split=> // x hx.
have hInt z : U z -> norm_domain_interior N U z.
  by move=> hz; exact: ((norm_class_continuous hf) z hz).1.
have h0 z : U z -> has_norm_iterated_directional NY U f [::] z (f z).
  by move=> hz; split.
have h1 i' z : U z ->
    has_norm_iterated_directional NY U f [:: e i'] z (Df i' z).
  move=> hz; exact: (iterated_partial_step hNY h0 (hInt z hz) (hDf i' z hz)).
exists (fun i i' => p i i' x); split; last exact: hg.
move=> i i'.
exact: (iterated_partial_step hNY (h1 i') (hInt x hx) (hp i i' x hx)).
Qed.

(** Source for [elliptic_symbol_core_scale]: Federer 5.2.11, p. 547,
    the coordinate formula of S is homogeneous. *)
Lemma elliptic_symbol_core_scale (c : R) (p : 'I_m -> 'I_m -> Y) :
  elliptic_symbol_core A (fun i i' => c *: p i i') =
  c *: elliptic_symbol_core A p.
Proof.
rewrite /elliptic_symbol_core scaler_sumr; apply: eq_bigr=> i _.
rewrite scaler_sumr; apply: eq_bigr=> j _.
rewrite scaler_sumr; apply: eq_bigr=> i' _.
rewrite scaler_sumr; apply: eq_bigr=> l _.
rewrite (bilZl (inner_bilinear hY)) scalerA; congr (_ *: _).
by rewrite scalar_scaleE; ring.
Qed.

Section Profile.
Variable u : X.
Local Notation U := (fun x : X => is_true (dotX x u != 0)).
Variable Phi : nat -> R -> R.
Hypothesis hPhi : forall j t, (j < 2)%N -> t != 0 -> exists L : Hom R^o R^o,
  has_norm_differential abs abs (fun s : R => is_true (s != 0)) (Phi j) t L /\
  forall s, L s = s *: (Phi j.+1 t : R^o).
Hypothesis hPhi2 :
  norm_class hR hR (fun s : R => is_true (s != 0)) (Phi 2) 0.

(** Source for [dot_right]: the linear function xi = [x |-> x . u] of
    Federer 5.2.11, p. 548. *)
Definition dot_right : Hom X R^o.
Proof.
apply: (@HomMap R X R^o (fun v => dotX v u)).
apply/asboolP=> c x y.
change (dotX (c *: x + y) u = c * dotX x u + dotX y u).
by rewrite (bilDl (inner_bilinear hX)) (bilZl (inner_bilinear hX)).
Defined.

(** Source for [dot_rightE]: Federer 5.2.11, p. 548. *)
Lemma dot_rightE v : dot_right v = dotX v u.
Proof. by []. Qed.

(** Source for [dot_right_bounded]: Cauchy's inequality, Federer 1.7.1,
    p. 28. *)
Lemma dot_right_bounded : norm_bounded_linear N abs dot_right.
Proof.
exists (N u); split; first exact: inner_norm_nonnegative.
move=> v; rewrite dot_rightE mulrC; exact: inner_cauchy.
Qed.

(** Source for [profile_domain_interior]: R^m ~ ker xi is open,
    Federer 5.2.11, p. 548. *)
Lemma profile_domain_interior (a : X) : U a -> norm_domain_interior N U a.
Proof.
move=> ha.
have hpos : 0 < `|dotX a u| by rewrite normr_gt0.
have hc : 0 < N u + 1 by rewrite ltr_wpDl // inner_norm_nonnegative.
exists (`|dotX a u| / (N u + 1)); split; first exact: divr_gt0.
move=> h hh; apply/negP=> /eqP h0.
rewrite (bilDl (inner_bilinear hX)) in h0.
have hE : dotX h u = - dotX a u by apply/eqP; rewrite -addr_eq0 addrC h0.
have hC := inner_cauchy hX h u.
rewrite hE normrN in hC.
have hlt : N h * N u < `|dotX a u|.
  apply: (le_lt_trans (y := N h * (N u + 1))).
    by rewrite ler_wpM2l ?inner_norm_nonnegative // lerDl ler01.
  by rewrite -ltr_pdivlMr.
by move: (le_lt_trans hC hlt); rewrite ltxx.
Qed.

(** Source for [profile_scalar_class]: Federer 3.1.11, p. 221: G with
    derivatives G', G'' on R ~ {0} and G'' continuous there is of
    class 2 on R ~ {0}; G' is of class 1. *)
Lemma profile_scalar_class :
  norm_class hR hR (fun s : R => is_true (s != 0)) (Phi 1) 1 /\
  norm_class hR hR (fun s : R => is_true (s != 0)) (Phi 0) 2.
Proof.
have h1 : norm_class hR hR (fun s : R => is_true (s != 0)) (Phi 1) 1.
  apply: (@scalar_class_successor R R^o abs hR
    (fun s : R => is_true (s != 0)) (Phi 1) (Phi 2) 0 _ hPhi2)=> a ha.
  exact: hPhi.
split=> //.
apply: (@scalar_class_successor R R^o abs hR
  (fun s : R => is_true (s != 0)) (Phi 0) (Phi 1) 1 _ h1)=> a ha.
exact: hPhi.
Qed.

(** Source for [profile_smooth]: Federer 3.1.11, p. 220, composition:
    G_j o xi is of class 2 - j on R^m ~ ker xi, Federer 5.2.11, p. 548. *)
Lemma profile_class j : (j < 2)%N ->
  norm_class hN hR U (fun x => (Phi j (dotX x u) : R^o)) (2 - j).
Proof.
move=> hj.
have hL : norm_class hN hR U dot_right (2 - j).
  apply: norm_class_linear=> //; first exact: profile_domain_interior.
  exact: dot_right_bounded.
have [h1 h0] := profile_scalar_class.
case: j hj hL=> [|[|]] // _ hL.
- by apply: (norm_class_compose_on _ hL h0).
- by apply: (norm_class_compose_on _ hL h1).
Qed.

(** Source for [profile_differential]: Federer 3.1.1, p. 209, chain
    rule: for x . u <> 0 the differential of x |-> G_j(x . u) at a is
    v |-> (v . u) G_(j+1)(a . u). *)
Lemma profile_differential j (a : X) : (j < 2)%N -> U a ->
  exists L : Hom X R^o,
    has_norm_differential N abs U (fun x => (Phi j (dotX x u) : R^o)) a L /\
    forall v, L v = dotX v u * Phi j.+1 (dotX a u).
Proof.
move=> hj ha.
have [M [hM hMv]] := hPhi hj ha.
have hQ := norm_differential_linear hN hR
  (@norm_full_domain_interior R X N a) dot_right_bounded.
have hC := norm_differential_chain hN hR hR hQ hM.
exists (hom_comp M dot_right); split.
  apply: (norm_differential_restrict _ (profile_domain_interior ha) hC).
  by move=> x hx; split.
by move=> v; rewrite hom_compE hMv dot_rightE.
Qed.

(** Source for [profile_partial]: Federer 3.1.1, p. 211:
    D_i G_j(x . u) = u_i G_(j+1)(x . u) for x . u <> 0. *)
Lemma profile_partial j (i : 'I_m) (a : X) : (j < 2)%N -> U a ->
  has_norm_partial_derivative abs (fun x => (Phi j (dotX x u) : R^o)) a i
    (u i * Phi j.+1 (dotX a u)).
Proof.
move=> hj ha; have [L [hL hLv]] := profile_differential hj ha.
have hP := norm_differential_partial hN hR hL i.
by rewrite hLv (inner_symmetric hX) euclidean_inner_basis in hP.
Qed.

(** Source for [partial_scale_left]: Federer 3.1.1, p. 211:
    D_i (c g) = c D_i g. *)
Lemma partial_scale_left (g : X -> R^o) (c : R) (a : X) (i : 'I_m) (p : R) :
  has_norm_partial_derivative abs g a i p ->
  has_norm_partial_derivative abs (fun x => (c * g x : R^o)) a i (c * p).
Proof.
move=> hg; have hS := punctured_limit_scale_vector hR (c : R^o) hg.
move=> eps heps; have [d [hd hb]] := hS eps heps.
exists d; split=> // t ht; have := hb t ht.
congr (_ < _); congr `|_|; rewrite !scalar_scaleE; ring.
Qed.

(** Source for [partial_scale_vector]: Federer 3.1.1, p. 211:
    D_i (g y) = (D_i g) y for a constant vector y. *)
Lemma partial_scale_vector (g : X -> R^o) (y : Y) (a : X) (i : 'I_m)
    (p : R) :
  has_norm_partial_derivative abs g a i p ->
  has_norm_partial_derivative NY (fun x => g x *: y) a i (p *: y).
Proof.
move=> hg eps heps.
have [d [hd hb]] := punctured_limit_scale_vector hNY y hg heps.
exists d; split=> // t ht; have := hb t ht.
have hE : t^-1 *: (g (a + t *: e i) *: y - g a *: y) =
    (t^-1 *: (g (a + t *: e i) - g a)) *: y.
  by rewrite -scalerBl scalerA.
by rewrite hE.
Qed.

(** Source for [profile_partial_scaled]: Federer 3.1.1, p. 211:
    D_i [c G_j(x . u)] = c u_i G_(j+1)(x . u) for x . u <> 0. *)
Lemma profile_partial_scaled j (c : R) (i : 'I_m) (a : X) :
  (j < 2)%N -> U a ->
  has_norm_partial_derivative abs (fun x => (c * Phi j (dotX x u) : R^o)) a i
    (c * u i * Phi j.+1 (dotX a u)).
Proof.
move=> hj ha; have hP := profile_partial i hj ha.
have -> : c * u i * Phi j.+1 (dotX a u) = c * (u i * Phi j.+1 (dotX a u)).
  by rewrite mulrA.
exact: partial_scale_left hP.
Qed.

(** Source for [federer_5_2_11_profile_second]: Federer 5.2.11, p. 548,
      D^2[(G o xi) y](x)(e_i, e_k) = G''[xi(x)] xi_i xi_k y
    whenever x is not in ker xi, with xi(x) = x . u; this is
    D^2[(G o xi) y](x) = G''[xi(x)](xi o xi / 2) y. *)
Theorem federer_5_2_11_profile_second (y : Y) (i i' : 'I_m) (a : X) :
  U a ->
  has_norm_iterated_directional NY U (fun x => Phi 0 (dotX x u) *: y)
    [:: e i; e i'] a ((Phi 2 (dotX a u) * (u i * u i')) *: y).
Proof.
move=> ha.
have hInt := profile_domain_interior.
have h0 z : U z -> has_norm_iterated_directional NY U
    (fun x => Phi 0 (dotX x u) *: y) [::] z (Phi 0 (dotX z u) *: y).
  by move=> hz; split.
have h1 z : U z -> has_norm_iterated_directional NY U
    (fun x => Phi 0 (dotX x u) *: y) [:: e i'] z
    ((u i' * Phi 1 (dotX z u)) *: y).
  move=> hz; apply: (iterated_partial_step hNY h0 (hInt z hz)).
  exact: (partial_scale_vector y (profile_partial i' (isT : (0 < 2)%N) hz)).
apply: (iterated_partial_step hNY h1 (hInt a ha)).
have hP := profile_partial_scaled (u i') i (isT : (1 < 2)%N) ha.
have -> : Phi 2 (dotX a u) * (u i * u i') = u i' * u i * Phi 2 (dotX a u).
  by ring.
exact: (partial_scale_vector y hP).
Qed.

(** Source for [profile_vector_class]: Federer 5.2.11, p. 548:
    (G o xi) y is of class 2 on R^m ~ ker xi. *)
Lemma profile_vector_class (y : Y) :
  norm_class hN hNY U (fun x => Phi 0 (dotX x u) *: y) 2.
Proof.
apply: norm_class_scalar_product.
  exact: (profile_class (isT : (0 < 2)%N)).
by apply: norm_class_constant=> x hx; exact: profile_domain_interior.
Qed.

(** Source for [federer_5_2_11_profile_operator]: Federer 5.2.11,
    p. 548,
      L[(G o xi) y](x) = G''[xi(x)] S_xi(y)
    whenever x is in R^m ~ ker xi. *)
Theorem federer_5_2_11_profile_operator (y : Y) :
  is_elliptic_operator_value U (fun x => Phi 0 (dotX x u) *: y)
    (fun x => Phi 2 (dotX x u) *: elliptic_symbol A u y).
Proof.
split; first exact: profile_vector_class.
move=> x hx.
exists (fun i i' => (Phi 2 (dotX x u) * (u i * u i')) *: y); split.
  by move=> i i'; exact: federer_5_2_11_profile_second.
rewrite /elliptic_symbol -elliptic_symbol_core_scale.
congr elliptic_symbol_core; apply: funext=> i; apply: funext=> i'.
by rewrite scalerA.
Qed.

(** Source for [federer_5_2_11_profile_laplacian]: Federer 5.2.11,
    p. 548,
      Lap(G o xi)(x) = G''[xi(x)] |xi|^2
    whenever x is in R^m ~ ker xi, with the Laplacian
    Lap f = sum_i D_ii f of 5.2.10, p. 545. *)
Theorem federer_5_2_11_profile_laplacian (a : X) : U a ->
  exists p : 'I_m -> R,
    (forall i, has_norm_iterated_directional abs U
      (fun x => (Phi 0 (dotX x u) : R^o)) [:: e i; e i] a (p i)) /\
    \sum_i p i = Phi 2 (dotX a u) * dotX u u.
Proof.
move=> ha.
have hInt := profile_domain_interior.
have h0 z : U z -> has_norm_iterated_directional abs U
    (fun x => (Phi 0 (dotX x u) : R^o)) [::] z (Phi 0 (dotX z u)).
  by move=> hz; split.
have h1 i z : U z -> has_norm_iterated_directional abs U
    (fun x => (Phi 0 (dotX x u) : R^o)) [:: e i] z (u i * Phi 1 (dotX z u)).
  move=> hz; apply: (iterated_partial_step hR h0 (hInt z hz)).
  exact: profile_partial (isT : (0 < 2)%N) hz.
exists (fun i => u i * u i * Phi 2 (dotX a u)); split.
  move=> i; apply: (iterated_partial_step hR (h1 i) (hInt a ha)).
  exact: profile_partial_scaled (isT : (1 < 2)%N) ha.
by rewrite -mulr_suml mulrC.
Qed.
End Profile.
End EllipticOperator.
