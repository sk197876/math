(** Federer (1969), 5.2.15, pp. 554–558: the Hölder classes of the
    coefficients and of the maps Omega_s in the induction of the proof
    on p. 558 (MK2 lem:ho:tower, ll. 2595–2606, thm:ho, ll. 2995–3007).
    Write C^(j,delta) for [is_holder_jet_class] on U. Under the
    hypotheses of 5.2.15 with q + 1 in place of q (so G is of class
    q + 2) and f in C^(q,delta):
    - D_s f is in C^(q - size s, delta) (3.1.11, p. 223);
    - psi(x) = [x, f(x), Df(x)] is in C^(q-1,delta);
    - the coefficients y |-> <tau o sigma, A(y)> are in C^(q-1,delta);
    - Omega_s is in C^(q - size s, delta) for 1 <= size s <= q - 1;
      in particular Omega_s is of class 1 with Hölder differential for
      size s = q - 1, as needed for the difference quotients eta_nu,
      zeta_nu of p. 558.
    The composition with a function F of class j + 1 on an open subset
    of R^m x R^(n-m) x Hom(R^m, R^(n-m)) uses the chain rule of 3.1.11,
    p. 221, and the coordinates of the product inner product space of
    1.7.11, p. 36. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  CoordinateProjection EuclideanCoordinateTopology EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness ProductInner ScalarInnerProduct RealNormUP
  NormMetric NormBoundedLinearTopology NormDifferentialUP NormClassOneUP
  NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormRegularityFiniteSum NormClassZeroTopology NormDifferentialLinear
  ProductInnerDifferential
  NormHigherDifferentialUP NormHigherDifferentialFirst
  ContinuousMultilinearUP ContinuousMultilinearOne ContinuousMultilinearSealed
  RealPower SymmetricForms FrozenCoefficientRemainder ClassOneWeakHarmonic
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityJetBounds RegularityQ2Data RegularityOmega
  RegularityLiftCalculus RegularityLinearCalculus RegularityLinearStep
  RegularityOmegaClasses RegularityOmegaOrder RegularityHolderCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityHolderNearCompose.
Variables (R : realType) (m : nat) (Wp W : lmodType R).
Variables (Cp : Wp -> Wp -> R) (C : W -> W -> R).
Hypotheses (hCp : is_inner_product Cp) (hC : is_inner_product C).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).

Let lt_min2 (a r1 r2 : R) : a < Num.min r1 r2 -> a < r1 /\ a < r2.
Proof. by rewrite lt_min=> /andP. Qed.

(** Source for [regularity_holder_near_compose]: Federer 5.2.1, p. 532,
    and 3.1.1, p. 210: F o u satisfies local Hölder conditions if u is
    continuous and does, and F is of class 1 near the values of u. *)
Lemma regularity_holder_near_compose (U : set X) (Vs : set Wp)
    (u : X -> Wp) (F : Wp -> W) delta :
  norm_class (inner_norm_real_norm hCp) (inner_norm_real_norm hC) Vs F 1 ->
  norm_class_zero NX (inner_norm hCp) U u ->
  @regularity_holder_near R m Wp Cp hCp U u delta ->
  (forall x, U x -> Vs (u x)) ->
  @regularity_holder_near R m W C hC U (fun x => F (u x)) delta.
Proof.
move=> hF hu hn hUV b hb.
have [rho [L [hrho [hL [_ hLip]]]]] :=
  regularity_class_one_local_lipschitz hF (hUV b hb).
have [r1 [hr1 hc1]] := norm_class_zero_local_control GX hu hb hrho.
have [r2 [c [hr2 [hc [hU2 hb2]]]]] := hn b hb.
exists (Num.min r1 r2), (L * c); split; first by rewrite lt_min hr1 hr2.
split; first exact: mulr_ge0.
split; first by move=> z /lt_min2 [_ hz]; exact: hU2.
move=> x y /lt_min2 [hx1 hx2] /lt_min2 [hy1 hy2].
have [_ hux] := hc1 x hx1; have [_ huy] := hc1 y hy1.
apply: le_trans (hLip _ _ hux huy) _.
by rewrite -mulrA; apply: ler_wpM2l=> //; exact: hb2.
Qed.
End RegularityHolderNearCompose.

Section RegularityHolderPartials.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation HC U g j delta := (is_holder_jet_class hC U g j delta).
Local Notation Dp := (regularity_partial hC).
Local Notation hS := (scalar_inner_productP R).

(** Source for [regularity_holder_class_lower_le]: Federer 5.2.15,
    p. 558: the condition of order j implies those of lower order. *)
Lemma regularity_holder_class_lower_le (U : set X) (g : X -> W) j l delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> (l <= j)%N -> HC U g j delta -> HC U g l delta.
Proof.
move=> hU hd hd1; elim: j=> [|j ih] hl hg.
  by move: hl; rewrite leqn0=> /eqP ->.
move: hl; rewrite leq_eqVlt=> /orP [/eqP -> //|hl].
by apply: ih=> //; exact: regularity_holder_class_lower hU hd hd1 hg.
Qed.

(** Source for [regularity_holder_class_partial_seq]: Federer 3.1.11,
    p. 223, and 5.2.15, p. 558: D_s g satisfies the condition of order
    j - size s if g satisfies that of order j. *)
Lemma regularity_holder_class_partial_seq (U : set X) (g : X -> W)
    (s : seq 'I_m) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  (size s <= j)%N -> HC U g j delta -> HC U (Dp U g s) (j - size s) delta.
Proof.
move=> hU hd; elim: s=> [|i s ih] hs hg.
  rewrite subn0; apply: (regularity_holder_class_agree hU hd _ hg)=> x hx.
  by apply/esym; apply: (@regularity_partial_value R m W C hC U g [::] x
    (g x)); split.
have hs' : (size s < j)%N by exact: hs.
have hgs := ih (ltnW hs') hg.
have hj : (j - size s = (j - size (i :: s)).+1)%N.
  by rewrite /= subnS prednK // subn_gt0.
rewrite hj in hgs.
move: hgs=> /regularity_holder_jet_class_succ [_ hD].
apply: (regularity_holder_class_agree hU hd _ (hD i))=> x hx.
apply/esym; apply: (@regularity_partial_cons R m W C hC U g s i x _ hx).
exact: norm_class_lower hs hg.1.
Qed.

(** Source for [regularity_holder_class_sub]: Federer 5.2.15, p. 558:
    differences satisfy the condition of order j. *)
Lemma regularity_holder_class_sub (U : set X) (g1 g2 : X -> W) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> HC U g1 j delta -> HC U g2 j delta ->
  HC U (fun x => g1 x - g2 x) j delta.
Proof.
move=> hU hd hd1 h1 h2.
have hm := regularity_holder_class_scalar hU hd hd1
  (@regularity_holder_class_constant R m R^o _ hS U (-1) j delta hU hd hd1)
  h2.
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_add hU hd h1 hm)).
by move=> x _; rewrite scaleN1r.
Qed.
End RegularityHolderPartials.

Section RegularityOmegaHolder.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation NT := (real_norm_metric_space GX).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation ip w := (@regularity_inner_functional R P _ hP w).

(** Source for [regularity_first_field]: Federer 3.1.11, pp. 218–219:
    for F of class 1 on V the differential of F at z is
    w |-> <w, DF(z)>. *)
Lemma regularity_first_field (V : set P) (F : P -> R^o) (z : P) :
  norm_class GP GS V F 1 -> V z ->
  exists L : Hom P R^o, has_norm_differential NP NS V F z L /\
    forall w, L w = regularity_first V F w z.
Proof.
move=> hF hz.
have [hJ _] := @regularity_jet_bound_fields R P R^o NP NS GP GS V F 1 hF.
have h1 := hJ 1%N (leqnn 1) z hz.
have hD := (@norm_higher_differential_first R P R^o NP NS GP GS ZG evG ZNG
  hZG V F z _).1 h1.
eexists; split; first exact: hD.
move=> w; rewrite /regularity_first /=.
congr (evG 1%N _ _).
by apply/ffunP=> j; rewrite !ffunE (ord1 j).
Qed.

(** Source for [regularity_coordinate_family]: the orthonormal basis
    of R^m x R^(n-m) x Hom(R^m, R^(n-m)) with the product inner product
    of 1.7.11, p. 36, made of the coordinate vectors of R^m and
    R^(n-m) and the rank one maps of 1.7.9, p. 35. *)
Definition regularity_coordinate_family (b : IP) : P :=
  match b with
  | inl (inl l) => ((e l, 0), 0)
  | inl (inr r) => ((0, ey r), 0)
  | inr p => ((0, 0), E p)
  end.

Let bil0r (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (x : V) : B x 0 = 0.
Proof.
have h := bilZr (inner_bilinear hB) 0 x 0.
by rewrite scale0r in h; rewrite h /GRing.scale /= mul0r.
Qed.

Let big_scale_fst (A B : lmodType R) (J : Type) (r : seq J) (c : J -> R)
    (F : J -> (A * B)%type) :
  (\sum_(j <- r) c j *: F j).1 = \sum_(j <- r) c j *: (F j).1.
Proof.
elim: r=> [|j r ih]; first by rewrite !big_nil.
by rewrite !big_cons -ih.
Qed.

Let big_scale_snd (A B : lmodType R) (J : Type) (r : seq J) (c : J -> R)
    (F : J -> (A * B)%type) :
  (\sum_(j <- r) c j *: F j).2 = \sum_(j <- r) c j *: (F j).2.
Proof.
elim: r=> [|j r ih]; first by rewrite !big_nil.
by rewrite !big_cons -ih.
Qed.

(** Source for [regularity_coordinate_family_span]: Federer 1.7.9,
    p. 35, and 1.7.11, p. 36: w = sum_b (w . E_b) E_b. *)
Lemma regularity_coordinate_family_span (w : P) :
  w = \sum_(b : IP) ip (regularity_coordinate_family b) w *:
    regularity_coordinate_family b.
Proof.
case: w=> [[a y] s].
have hc1 l : ip (regularity_coordinate_family (inl (inl l))) ((a, y), s) =
    a l.
  rewrite /= !product_innerE /= (bil0r hY) (bil0r hH) !addr0.
  exact: euclidean_inner_basis.
have hc2 r : ip (regularity_coordinate_family (inl (inr r))) ((a, y), s) =
    y r.
  rewrite /= !product_innerE /= (bil0r hX) (bil0r hH) add0r addr0.
  exact: euclidean_inner_basis.
have hc3 p : ip (regularity_coordinate_family (inr p)) ((a, y), s) =
    Q s (E p).
  by rewrite /= !product_innerE /= (bil0r hX) (bil0r hY) !add0r.
have hP3 (z : P) : z = ((z.1.1, z.1.2), z.2) by case: z=> [[]].
pose c b := ip (regularity_coordinate_family b) ((a, y), s).
have hS1 : (\sum_(b : IP) c b *: regularity_coordinate_family b).1 =
    \sum_(b : IP) c b *: (regularity_coordinate_family b).1.
  exact: big_scale_fst.
have hS11 : (\sum_(b : IP) c b *: regularity_coordinate_family b).1.1 =
    \sum_(b : IP) c b *: (regularity_coordinate_family b).1.1.
  rewrite hS1; exact: big_scale_fst.
have hS12 : (\sum_(b : IP) c b *: regularity_coordinate_family b).1.2 =
    \sum_(b : IP) c b *: (regularity_coordinate_family b).1.2.
  rewrite hS1; exact: big_scale_snd.
have hS2 : (\sum_(b : IP) c b *: regularity_coordinate_family b).2 =
    \sum_(b : IP) c b *: (regularity_coordinate_family b).2.
  exact: big_scale_snd.
rewrite -/(c _) [RHS]hP3 hS11 hS12 hS2.
congr ((_, _), _); rewrite !big_sumType /=.
- rewrite [X in (X + _) + _](eq_bigr (fun l => a l *: e l)); last first.
    by move=> l _; rewrite /c hc1.
  rewrite [X in (_ + X) + _]big1; last by move=> r _; exact: scaler0.
  rewrite [X in _ + X]big1; last by move=> p _; exact: scaler0.
  by rewrite !addr0 euclidean_coordinate_expansion.
- rewrite [X in (_ + X) + _](eq_bigr (fun r => y r *: ey r)); last first.
    by move=> r _; rewrite /c hc2.
  rewrite [X in (X + _) + _]big1; last by move=> l _; exact: scaler0.
  rewrite [X in _ + X]big1; last by move=> p _; exact: scaler0.
  by rewrite add0r addr0 euclidean_coordinate_expansion.
- rewrite [X in _ + X](eq_bigr (fun p => Q s (E p) *: E p)); last first.
    by move=> p _; rewrite /c hc3.
  rewrite [X in (X + _) + _]big1; last by move=> l _; exact: scaler0.
  rewrite [X in (_ + X) + _]big1; last by move=> r _; exact: scaler0.
  by rewrite !add0r -regularity_hom_expansion.
Qed.

(** Source for [regularity_holder_class_compose]: Federer 3.1.11,
    p. 221, and 5.2.15, p. 558: if u : U -> V satisfies the condition
    of order j and F is of class j + 1 on V, then F o u satisfies the
    condition of order j, 0 < delta <= 1. *)
Lemma regularity_holder_class_compose (V : set P) (U : set X) (u : X -> P)
    j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> is_holder_jet_class hP U u j delta ->
  (forall x, U x -> V (u x)) ->
  forall F : P -> R^o, norm_class GP GS V F j.+1 ->
  is_holder_jet_class hS U (fun x => F (u x)) j delta.
Proof.
move=> hU hd hd1; elim: j u=> [|j ih] u hu hUV F hF.
  move: hu=> /(@regularity_holder_jet_zero_near R m P _ hP _ _ _ hU hd)
    [hcu hnu].
  apply/(@regularity_holder_jet_zero_near R m R^o _ hS _ _ _ hU hd); split.
    apply/(regularity_scalar_class GX).
    exact: norm_class_compose_on hUV hcu (norm_class_lower (leq0n 1) hF).
  apply: (regularity_holder_near_compose _ _ hnu hUV).
    exact: (regularity_scalar_class GP V F 1).2 hF.
  exact: (norm_class_zeroP GX GP U u).1 hcu.
move: (hu)=> /regularity_holder_jet_class_succ [hu1 hDu].
have hF1 : norm_class GP GS V F 1 := norm_class_lower (isT : (1 <= j.+2)%N) hF.
apply/regularity_holder_jet_class_succ; split.
  apply/(regularity_scalar_class GX).
  exact: norm_class_compose_on hUV hu1 hF1.
move=> i.
pose Eb := regularity_coordinate_family.
have hterm (b : IP) : is_holder_jet_class hS U (fun x =>
    ip (Eb b) (regularity_partial hP U u [:: i] x) *:
      (regularity_first V F (Eb b) (u x) : R^o)) j delta.
  apply: regularity_holder_class_scalar=> //.
    exact: (regularity_holder_class_linear hU hd
      (regularity_inner_functional_bounded hP (Eb b)) (hDu i)).
  apply: (ih _ (regularity_holder_class_lower hU hd hd1 hu) hUV).
  exact: (regularity_first_class (Eb b) (isT : (1 <= j.+1)%N) hF).
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_sum (index_enum IP) hU hd hd1 hterm)).
move=> x hx.
have [Lu [hLu hLue]] := regularity_partial_first_class (leqnn 1) hu1 hx.
have [LF [hLF hLFe]] := regularity_first_field hF1 (hUV x hx).
have hc := norm_differential_compose_on GX GP GS hUV hLu hLF.
have hc' := (@regularity_scalar_differential R X NX U (fun x => F (u x)) x
  (hom_comp LF Lu)).2 hc.
rewrite (regularity_partial_first i hc') hom_compE -hLue.
rewrite [in LF _](regularity_coordinate_family_span
  (regularity_partial hP U u [:: i] x)).
rewrite -hom_as_linearE linear_sum; apply: eq_bigr=> b _.
by rewrite linearZ /= -[hom_as_linear LF _]/(LF _) hLFe.
Qed.

Let hPcS j : norm_bounded_linear NY (inner_norm hS) (Pc j).
Proof. by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
Qed.

(** Source for [regularity_holder_class_differential]: Federer 3.1.11,
    p. 223, and 1.7.9, p. 35: Df(x) = sum_p <e_p1, D_p1 f(x)>_p2 E_p,
    so Df satisfies the condition of order j if f satisfies that of
    order j + 1. *)
Lemma regularity_holder_class_differential (U : set X) (f : X -> Y) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> is_holder_jet_class hY U f j.+1 delta ->
  is_holder_jet_class hH U (D U f) j delta.
Proof.
move=> hU hd hd1 /regularity_holder_jet_class_succ [hf1 hDf].
have ht (p : I) : is_holder_jet_class hH U (fun x =>
    Pc p.2 (regularity_partial hY U f [:: p.1] x) *: E p) j delta.
  apply: (regularity_holder_class_scalar hU hd hd1).
    exact: (regularity_holder_class_linear hU hd (hPcS p.2) (hDf p.1)).
  exact: (@regularity_holder_class_constant R m H _ hH U (E p) j delta hU
    hd hd1).
apply: (regularity_holder_class_agree hU hd _
  (regularity_holder_class_sum (index_enum I) hU hd hd1 ht))=> x hx.
rewrite [RHS]regularity_hom_expansion; apply: eq_bigr=> p _.
rewrite elliptic_rank_one_pairing.
by rewrite (regularity_partial_first_euclidean p.1 (leqnn 1) hf1 hx).
Qed.

(** Source for [regularity_holder_class_lift]: Federer 5.2.15(3),
    p. 554, and 5.2.15, p. 558: psi(x) = [x, f(x), Df(x)] satisfies the
    condition of order j if f satisfies that of order j + 1. *)
Lemma regularity_holder_class_lift (U : set X) (f : X -> Y) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 -> is_holder_jet_class hY U f j.+1 delta ->
  is_holder_jet_class hP U (regularity_lift U f) j delta.
Proof.
move=> hU hd hd1 hf.
have hb : norm_bounded_linear NX NX (regularity_identity_hom R m).
  by exists 1; split=> // h; rewrite mul1r.
have hid : is_holder_jet_class hX U (fun x => x) j delta.
  apply: (regularity_holder_class_of_class hU hd hd1).
  exact: (norm_class_linear GX GX j.+1 hU hb).
have hf0 := regularity_holder_class_lower hU hd hd1 hf.
have hDf := regularity_holder_class_differential hU hd hd1 hf.
exact: (regularity_holder_class_pair hU hd hd1
  (regularity_holder_class_pair hU hd hd1 hid hf0) hDf).
Qed.

(** Source for [regularity_holder_linear_omega_step]: Federer
    5.2.15(10), p. 554, and the induction on p. 558: if g, Omega and
    the maps y |-> <tau o sigma, A(y)> satisfy the condition of order
    j + 1, then Omega' satisfies that of order j, 0 < delta <= 1. *)
Lemma regularity_holder_linear_omega_step (U : set X)
    (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (i : 'I_m) j delta :
  (forall y, U y -> norm_domain_interior NX U y) -> 0 < delta ->
  delta <= 1 ->
  (forall tau sigma, is_holder_jet_class hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) j.+1 delta) ->
  is_holder_jet_class hY U g j.+1 delta ->
  is_holder_jet_class hH U Om j.+1 delta ->
  is_holder_jet_class hH U (regularity_linear_omega_step U A Om g i) j delta.
Proof.
move=> hU hd hd1 hA /regularity_holder_jet_class_succ [hg1 hDg]
  /regularity_holder_jet_class_succ [_ hDO].
have hA1 tau sigma : norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1.
  by have /regularity_holder_jet_class_succ [h _] := hA tau sigma.
have hDA tau sigma l : is_holder_jet_class hS U (regularity_partial hS U
    (fun y => (A y [tuple tau; sigma] : R^o)) [:: l]) j delta.
  by have /regularity_holder_jet_class_succ [_ h] := hA tau sigma.
pose cf (r : I) x : R^o :=
  regularity_inner_functional hH (E r) (regularity_partial hH U Om [:: i] x) -
  \sum_(r' : I) Pc r'.2 (regularity_partial hY U g [:: r'.1] x) *:
    regularity_partial hS U (fun y => (A y [tuple E r'; E r] : R^o))
      [:: i] x.
have hcf r : is_holder_jet_class hS U (cf r) j delta.
  apply: (regularity_holder_class_sub hU hd hd1).
    exact: (regularity_holder_class_linear hU hd
      (regularity_inner_functional_bounded hH (E r)) (hDO i)).
  apply: (regularity_holder_class_sum (index_enum I) hU hd hd1)=> r'.
  apply: (regularity_holder_class_scalar hU hd hd1); last exact: hDA.
  exact: (regularity_holder_class_linear hU hd (hPcS r'.2) (hDg r'.1)).
have hsum := regularity_holder_class_sum (index_enum I) hU hd hd1
  (fun r : I => regularity_holder_class_scalar hU hd hd1 (hcf r)
    (@regularity_holder_class_constant R m H _ hH U (E r) j delta hU hd
      hd1)).
apply: (regularity_holder_class_agree hU hd _ hsum)=> x hx.
rewrite [RHS]regularity_hom_expansion; apply: eq_bigr=> r _.
rewrite (regularity_linear_omega_stepE Om g i (E r) hA1 hx).
rewrite /regularity_linear_functional.
by rewrite (regularity_linear_frozen_partial i (E r) hU hA1 hg1 hx).
Qed.

Section RegularityHolderFederer.
Variables (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
  (delta : R) (A : X -> S_m H R^o 2).
Hypothesis hq : (2 <= q)%N.
Hypothesis hyp : federer_5_2_15_hypotheses q.+1 V G U f delta A.
Hypothesis hf : is_holder_jet_class hY U f q delta.
Local Notation Ds := (regularity_partial hY U f).
Local Notation psi := (regularity_lift U f).

Let hq1 : q.-1.+1 = q := prednK (leq_trans (isT : (0 < 2)%N) hq).
Let hU y : U y -> norm_domain_interior NX U y.
Proof.
have [_ [_ [_ [hUo _]]]] := hyp.
move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
by move: hUo; rewrite openE=> hUo; exact: hUo y hy.
Qed.
Let hd : 0 < delta := hyp.2.2.2.2.2.1.
Let hd1 : delta <= 1 := ltW hyp.2.2.2.2.2.2.1.
Let hfq : is_holder_jet_class hY U f q.-1.+1 delta.
Proof. by rewrite hq1. Qed.
Let hpsi : is_holder_jet_class hP U psi q.-1 delta :=
  regularity_holder_class_lift hU hd hd1 hfq.
Let hV : forall x, U x -> V (psi x) := hyp.2.2.2.2.2.2.2.2.1.
Let hG : norm_class GP GS V G q.+2 := hyp.2.2.1.

Let hsecond (w1 w2 : P) : is_holder_jet_class hS U
    (fun x => (regularity_second V G w1 w2 (psi x) : R^o)) q.-1 delta.
Proof.
apply: (regularity_holder_class_compose hU hd hd1 hpsi hV).
by rewrite hq1; exact: (regularity_second_class _ _ hG).
Qed.

Let hfirst (w : P) : is_holder_jet_class hS U
    (fun x => (regularity_first V G w (psi x) : R^o)) q.-1 delta.
Proof.
apply: (regularity_holder_class_compose hU hd hd1 hpsi hV).
rewrite hq1; exact: (regularity_first_class w
  (leq_trans (isT : (1 <= 2)%N) hq) (norm_class_lower (leqnSn _) hG)).
Qed.

(** Source for [regularity_holder_class_coefficient]: Federer 5.2.15(5),
    p. 554, and the induction on p. 558: the maps
    y |-> <tau o sigma, A(y)> satisfy the condition of order j for
    j <= q - 1. *)
Lemma regularity_holder_class_coefficient (tau sigma : H) j :
  (j <= q.-1)%N ->
  is_holder_jet_class hS U (fun y => (A y [tuple tau; sigma] : R^o)) j delta.
Proof.
move=> hj; apply: (regularity_holder_class_lower_le hU hd hd1 hj).
apply: (regularity_holder_class_agree hU hd _
  (hsecond ((0, 0), tau) ((0, 0), sigma))).
by move=> x hx; rewrite (hyp.2.2.2.2.2.2.2.2.2.2.1 x hx).
Qed.

(** Source for [regularity_holder_class_omega_first]: Federer
    5.2.15(9), p. 554, and the induction on p. 558: Omega_i satisfies
    the condition of order q - 1. *)
Lemma regularity_holder_class_omega_first (i : 'I_m) :
  is_holder_jet_class hH U (regularity_omega V G U f A [:: i]) q.-1 delta.
Proof.
have hDi : is_holder_jet_class hY U (Ds [:: i]) q.-1 delta.
  by move: hfq=> /regularity_holder_jet_class_succ [_ h]; exact: h i.
have hcoord j : is_holder_jet_class hS U (fun x => (Ds [:: i] x j : R^o))
    q.-1 delta.
  exact: (regularity_holder_class_linear hU hd (hPcS j) hDi).
have hc (p : I) : is_holder_jet_class hS U
    (fun x => (regularity_omega_first V G U f i x (E p) : R^o)) q.-1 delta.
  pose w := ((0, 0), E p) : P.
  have h2 := regularity_holder_class_add hU hd (hsecond w ((e i, 0), 0))
    (regularity_holder_class_sum (index_enum 'I_k) hU hd hd1
      (fun j => regularity_holder_class_scalar hU hd hd1 (hcoord j)
        (hsecond w ((0, ey j), 0)))).
  apply: (regularity_holder_class_agree hU hd _
    (regularity_holder_class_sub hU hd hd1 (hfirst ((0, E p (e i)), 0)) h2)).
  move=> x _; rewrite /regularity_omega_first.
  by rewrite (regularity_second_slot_expand _ _ _ _ (e i) (Ds [:: i] x)).
have hsum := regularity_holder_class_sum (index_enum I) hU hd hd1
  (fun p : I => regularity_holder_class_scalar hU hd hd1 (hc p)
    (@regularity_holder_class_constant R m H _ hH U (E p) q.-1 delta hU hd
      hd1)).
by apply: (regularity_holder_class_agree hU hd _ hsum).
Qed.

(** Source for [regularity_holder_class_omega]: Federer 5.2.15(8) and
    (10), p. 554, and the induction on p. 558: Omega_s satisfies the
    condition of order q - size s whenever 1 <= size s <= q - 1. *)
Lemma regularity_holder_class_omega (s : seq 'I_m) :
  (1 <= size s <= q.-1)%N ->
  is_holder_jet_class hH U (regularity_omega V G U f A s) (q - size s) delta.
Proof.
elim/last_ind: s=> [|s i ih] //; rewrite size_rcons=> /andP [_ hsz].
have [->|hs] := eqVneq s [::].
  by rewrite subn1; exact: regularity_holder_class_omega_first.
have hs0 : (0 < size s)%N by rewrite lt0n size_eq0.
have hsq : (size s < q)%N := leq_trans hsz (leq_pred q).
rewrite (regularity_omega_rcons_linear V G U f A i hs0).
apply: (@regularity_holder_linear_omega_step U A _ _ i _ delta hU hd hd1).
- move=> tau sigma; rewrite subnSK //.
  apply: regularity_holder_class_coefficient.
  by rewrite -subn1 leq_sub2l.
- rewrite subnSK //.
  exact: (regularity_holder_class_partial_seq hU hd (ltnW hsq) hf).
- rewrite subnSK //; apply: ih; rewrite hs0 /=.
  exact: leq_trans (leqnSn _) hsz.
Qed.

(** Source for [regularity_omega_holder_classes]: Federer 5.2.15,
    p. 558, the induction step: under (1)–(6) for q + 1 and f in
    C^(q,delta), the maps y |-> <tau o sigma, A(y)> belong to
    C^(j,delta) for j <= q - 1, Omega_s to C^(j,delta) for
    1 <= size s <= q - 1 and j <= q - size s, and D_s f to C^(j,delta)
    for size s <= q and j <= q - size s. *)
Theorem regularity_omega_holder_classes :
  (forall (j : nat) (tau sigma : H), (j <= q.-1)%N ->
    is_holder_jet_class hS U (fun y => (A y [tuple tau; sigma] : R^o))
      j delta) /\
  (forall (s : seq 'I_m) (j : nat), (1 <= size s <= q.-1)%N ->
    (j <= q - size s)%N ->
    is_holder_jet_class hH U (regularity_omega V G U f A s) j delta) /\
  (forall (s : seq 'I_m) (j : nat), (size s <= q)%N ->
    (j <= q - size s)%N ->
    is_holder_jet_class hY U (regularity_partial hY U f s) j delta).
Proof.
split; first by move=> j tau sigma; exact: regularity_holder_class_coefficient.
split=> s j hs hj; apply: (regularity_holder_class_lower_le hU hd hd1 hj).
  exact: regularity_holder_class_omega.
exact: (regularity_holder_class_partial_seq hU hd hs hf).
Qed.
End RegularityHolderFederer.
End RegularityOmegaHolder.
