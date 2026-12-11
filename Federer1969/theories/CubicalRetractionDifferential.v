(** Federer (1969), 4.2.6, p. 404: "||D sigma_m(x)|| <= (1 + m)/u_m(x)
    for L^n almost all x in R^n".  The estimate is proved directly from
    the explicit coordinate formula of sigma_m, without 4.2.4.  At a
    generic point x (no integer coordinate, pairwise distinct distances
    from the even integers; see [cubical_generic_point_almost]) let z be
    the nearest even lattice point, c = x - z, l = u_m(x) = |c_k| and
    S = {i : |c_i| < l}.  For small h the ordering of the |c_i + h_i| is
    that of the |c_i|, hence u_m(x + h) = l + sg(c_k) h_k, and
      sigma_m(x + h)_i = z_i + (c_i + h_i)/(l + sg(c_k) h_k)  (i in S),
      sigma_m(x + h)_i = z_i + sg(c_i)                       (i not in S).
    The differential is
      L(h)_i = h_i/l - c_i sg(c_k) h_k / l^2  (i in S),   L(h)_i = 0,
    and ||L|| <= (1 + #S)/l <= (1 + m)/l because #S <= m.  Divergence:
    Federer derives the estimate on the images xi(B ~ W'') by the
    symmetries of 4.2.6; here the exceptional set is the null set of
    nongeneric points. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormDifferentialUP HomSpaceTopology EuclideanHomOperator
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  EuclideanCoordinateMetric EuclideanCubeRadius EuclideanCoordinateStaircase
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction CubicalRetractionNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalDifferentialScalar.
Variable R : realType.
Implicit Types (s t v : R).

(** Supporting: |t + s| = |t| + sg(t) s whenever |s| < |t|. *)
Lemma cubical_norm_shift t s : `|s| < `|t| -> `|t + s| = `|t| + Num.sg t * s.
Proof.
move=> hs; have [ht|ht|ht] := ltrgtP t 0.
- have hts : t + s < 0.
    by move: hs; rewrite (ltr0_norm ht) ltr_norml=> /andP [h1 h2]; lra.
  by rewrite (ltr0_norm ht) (ltr0_norm hts) ltr0_sg // mulN1r opprD.
- have hts : 0 < t + s.
    by move: hs; rewrite (gtr0_norm ht) ltr_norml=> /andP [h1 h2]; lra.
  by rewrite (gtr0_norm ht) (gtr0_norm hts) gtr0_sg // mul1r.
- by move: hs; rewrite ht normr0 ltNge normr_ge0.
Qed.

(** Supporting: sg(t + s) = sg(t) whenever |s| < |t|. *)
Lemma cubical_sg_shift t s : `|s| < `|t| -> Num.sg (t + s) = Num.sg t.
Proof.
move=> hs; have [ht|ht|ht] := ltrgtP t 0.
- have hts : t + s < 0.
    by move: hs; rewrite (ltr0_norm ht) ltr_norml=> /andP [h1 h2]; lra.
  by rewrite (ltr0_sg ht) (ltr0_sg hts).
- have hts : 0 < t + s.
    by move: hs; rewrite (gtr0_norm ht) ltr_norml=> /andP [h1 h2]; lra.
  by rewrite (gtr0_sg ht) (gtr0_sg hts).
- by move: hs; rewrite ht normr0 ltNge normr_ge0.
Qed.

(** Supporting: clamp(t/v) = sg(t) whenever 0 < v <= |t|. *)
Lemma cubical_clamp_sg t v : 0 < v -> v <= `|t| ->
  cubical_clamp (t / v) = Num.sg t.
Proof.
move=> hv htv; have [ht|ht|ht] := ltrgtP t 0.
- rewrite (ltr0_sg ht) cubical_clamp_le1 //.
  rewrite ler_pdivrMr // mulN1r; rewrite (ltr0_norm ht) in htv; lra.
- rewrite (gtr0_sg ht) cubical_clamp_ge1 //.
  rewrite ler_pdivlMr // mul1r; rewrite (gtr0_norm ht) in htv; lra.
- by rewrite ht normr0 in htv; lra.
Qed.

End CubicalDifferentialScalar.

Section CubicalOrderStable.
Variable R : realType.
Variable n : nat.

(** Supporting: the order statistic theta_m is attained at the same
    index for two families with the same comparisons to that index. *)
Lemma cubical_order_statistic_stable (a b : 'I_n -> R) m k :
  (m < n)%N -> cubical_order_statistic a m = a k ->
  (forall i, (a i <= a k) = (b i <= b k)) ->
  (forall i, (a k <= a i) = (b k <= b i)) ->
  cubical_order_statistic b m = b k.
Proof.
move=> hm ha hle hge; apply: cubical_order_statistic_unique=> //.
- have -> : #|[pred i | (b i <= b k)%R]| = #|[pred i | (a i <= a k)%R]|.
    by apply: eq_card=> i; rewrite !inE hle.
  by rewrite -ha; exact: cubical_order_statistic_lower.
- have -> : #|[pred i | (b k <= b i)%R]| = #|[pred i | (a k <= a i)%R]|.
    by apply: eq_card=> i; rewrite !inE hge.
  by rewrite -ha; exact: cubical_order_statistic_upper.
Qed.

End CubicalOrderStable.

Section CubicalRetractionDifferential.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y h : X) (m : nat).

(** Supporting: |v| <= #S r if |v_i| <= r for every i and v vanishes
    off S. *)
Lemma cubical_support_norm_bound (S : pred 'I_n) (v : X) (r : R) :
  0 <= r -> (forall i, `|v i| <= r) -> (forall i, ~~ S i -> v i = 0) ->
  NX v <= #|S|%:R * r.
Proof.
move=> hr hv hS.
have hs : \sum_(i < n) v i * v i <= #|S|%:R * r ^+ 2.
  rewrite (bigID (fun i => i \in S)) /= [X in _ + X]big1 ?addr0; last first.
    by move=> i /hS ->; rewrite mulr0.
  apply: le_trans (_ : \sum_(i in S) r ^+ 2 <= _).
    apply: ler_sum=> i _; rewrite -expr2 -[v i ^+ 2]real_normK ?num_real //.
    by rewrite (ler_sqr (normr_ge0 _) hr).
  by rewrite sumr_const mulr_natl.
have hk : (#|S|%:R : R) <= #|S|%:R ^+ 2.
  case: (posnP #|S|)=> [->|hp]; first by rewrite mulr0n sqr_ge0.
  by rewrite expr2 ler_peMl ?ler0n // ler1n.
rewrite -(ler_sqr (inner_norm_nonnegative _ v) (mulr_ge0 (ler0n _ _) hr))
  inner_norm_sqr exprMn /euclidean_inner_product.
apply: le_trans hs _; apply: ler_wpM2r=> //; exact: sqr_ge0.
Qed.

(** Supporting: the differential of sigma_m at a generic point, with
    S = {i : |c_i| < l}. *)
Definition cubical_retraction_derivative (S : pred 'I_n) (k : 'I_n)
    (c : X) (l : R) (h : X) : X :=
  [ffun i => if S i then h i / l - c i * (Num.sg (c k) * h k) / l ^+ 2
    else 0].

Lemma cubical_retraction_derivative_is_linear S k c l :
  linear (cubical_retraction_derivative S k c l).
Proof.
move=> a h1 h2; apply/ffunP=> i; rewrite /cubical_retraction_derivative.
rewrite !ffunE; case: (S i); last by rewrite scaler0 addr0.
by rewrite /GRing.scale /=; ring.
Qed.

HB.instance Definition _ S k c l :=
  GRing.isLinear.Build R X X *:%R (cubical_retraction_derivative S k c l)
    (cubical_retraction_derivative_is_linear S k c l).

(** Supporting: Federer 4.2.6, p. 404, at a generic point x and m < n:
    sigma_m is differentiable at x with ||D sigma_m(x)|| <=
    (1 + m)/u_m(x). *)
Lemma cubical_retraction_differential_generic m x :
  (m < n)%N -> cubical_generic_point x ->
  exists L : Hom X X,
    has_norm_differential NX NX [set y | 0 < u m y] (sigma m) x L /\
    forall h, NX (L h) <= (1 + m%:R) / u m x * NX h.
Proof.
move=> hm [hint hdist].
pose z : X := [ffun i => cubical_even_round (x i)].
have hz : cubical_even_point z.
  by move=> i; rewrite ffunE cubical_even_round_even.
pose c : X := x - z.
have hc i : c i = x i - z i by rewrite cubical_coordinate_subE.
have ha i : `|c i| = cubical_even_distance (x i) by rewrite hc ffunE.
have ha0 i : 0 < `|c i|.
  rewrite lt_neqAle normr_ge0 andbT eq_sym ha cubical_even_distance0.
  by apply: contra (hint i)=> /cubical_even_int.
have ha1 i : `|c i| < 1.
  rewrite ha cubical_even_distance_lt1.
  by apply: contra (hint i)=> /cubical_odd_int.
pose l := u m x.
have hlth : l = cubical_order_statistic (fun i => `|c i|) m.
  rewrite /l /cubical_retraction_weight hm; congr cubical_order_statistic.
  by apply: funext=> i; rewrite ha.
have [k hk] := cubical_order_statistic_entry (fun i => `|c i|) hm.
rewrite -hlth in hk.
have hl : 0 < l by rewrite hk.
have hne i : i != k -> `|c i| != l.
  by move=> hik; rewrite hk !ha; exact: hdist.
pose S : pred 'I_n := fun i => `|c i| < l.
have hcardS : (#|S| <= m)%N.
  have hu := cubical_order_statistic_upper (fun i => `|c i|) hm.
  rewrite -hlth in hu.
  have hC := cardC S; rewrite card_ord in hC.
  have e : #|[pred i | (l <= `|c i|)%R]| = #|[predC S]|.
    by apply: eq_card=> i; rewrite !inE /S /= leNgt.
  rewrite e in hu.
  by rewrite -(leq_add2r #|[predC S]|) hC -leq_subLR.
pose w i := Num.min `|c i|
  (Num.min (1 - `|c i|) (if i == k then 1 else `| `|c i| - l |)).
have hw i : 0 < w i.
  rewrite /w !lt_min ha0 subr_gt0 ha1 /=; case: eqP=> [_|/eqP hik].
    exact: ltr01.
  by rewrite normr_gt0 subr_eq0 hne.
pose dl := \big[Num.min/1]_(i < n) w i.
have hdl : 0 < dl.
  rewrite /dl; elim/big_ind: _ => [//|p q hp hq|i _]; last exact: hw.
  by rewrite lt_min hp hq.
have hdlw i : dl <= w i by exact: bigmin_le.
have hdla i : dl <= `|c i|.
  by apply: le_trans (hdlw i) _; rewrite /w ge_min lexx.
have hdl1 i : dl <= 1 - `|c i|.
  by apply: le_trans (hdlw i) _; rewrite /w !ge_min lexx orbT.
have hdlk i : i != k -> dl <= `| `|c i| - l |.
  move=> hik; apply: le_trans (hdlw i) _.
  by rewrite /w !ge_min (negbTE hik) lexx !orbT.
pose q h := Num.sg (c k) * h k.
have hloc h : NX h < dl / 2 ->
    [/\ u m (x + h) = l + q h, l / 2 <= l + q h &
      forall i, sigma m (x + h) i = z i +
        (if S i then (c i + h i) / (l + q h) else Num.sg (c i))].
  move=> hN.
  have hh i : `|h i| < dl / 2 :=
    le_lt_trans (euclidean_coordinate_norm_bound i h) hN.
  have hhc i : `|h i| < `|c i|.
    by have := hdla i; have := hh i; lra.
  have hyz i : (x + h) i - z i = c i + h i.
    by rewrite ffunE hc addrAC.
  have hb i : `|c i + h i| = `|c i| + Num.sg (c i) * h i.
    exact: cubical_norm_shift (hhc i).
  have hbd i : `|Num.sg (c i) * h i| < dl / 2.
    rewrite normrM normr_sg.
    have -> : c i != 0 by rewrite -normr_gt0.
    by rewrite mul1r.
  have hbd' i : - (dl / 2) < Num.sg (c i) * h i < dl / 2.
    by rewrite -ltr_norml.
  have hclose i : `|(x + h) i - z i| <= 1.
    rewrite hyz hb; have := hdl1 i; have /andP [h1 h2] := hbd' i; lra.
  pose b i := `|c i| + Num.sg (c i) * h i.
  have hcmp i : i != k ->
      (`|c i| < l -> b i < b k) /\ (l < `|c i| -> b k < b i).
    move=> hik; have hd := hdlk i hik.
    have /andP [i1 i2] := hbd' i; have /andP [k1 k2] := hbd' k.
    rewrite /b; split=> hlt.
    - have : dl <= l - `|c i|.
        by move: hd; rewrite ltr0_norm ?subr_lt0 // opprB.
      lra.
    - have : dl <= `|c i| - l by move: hd; rewrite gtr0_norm ?subr_gt0.
      lra.
  have hth : cubical_order_statistic b m = b k.
    apply: (@cubical_order_statistic_stable _ _ (fun i => `|c i|) b m k hm).
    - by rewrite -hlth.
    - move=> i; case: (eqVneq i k)=> [->|hik]; first by rewrite !lexx.
      have [h1 h2] := hcmp i hik.
      case: (ltgtP `|c i| l)=> [hlt|hgt|heq].
      + by rewrite -hk (ltW hlt) (ltW (h1 hlt)).
      + by rewrite -hk !leNgt hgt (h2 hgt).
      + by move: (hne i hik); rewrite heq eqxx.
    - move=> i; case: (eqVneq i k)=> [->|hik]; first by rewrite !lexx.
      have [h1 h2] := hcmp i hik.
      case: (ltgtP `|c i| l)=> [hlt|hgt|heq].
      + by rewrite -hk !leNgt hlt (h1 hlt).
      + by rewrite -hk (ltW hgt) (ltW (h2 hgt)).
      + by move: (hne i hik); rewrite heq eqxx.
  have hu : u m (x + h) = l + q h.
    rewrite (federer_4_2_6_weight_lattice hm hz hclose).
    have -> : (fun i => `|(x + h) i - z i|) = b.
      by apply: funext=> i; rewrite hyz hb.
    by rewrite hth /b /q hk.
  have hl2 : l / 2 <= l + q h.
    by have /andP [k1 k2] := hbd' k; have := hdla k; rewrite /q; lra.
  have hpos : 0 < u m (x + h) by rewrite hu; lra.
  split=> // i.
  rewrite (federer_4_2_6_retraction_lattice hz hclose hpos) hyz hu.
  rewrite /S; case: ifP=> hS.
  - have hik : i != k by apply: contraTneq hS=> ->; rewrite -hk ltxx.
    have hlt := (hcmp i hik).1 hS.
    congr (_ + _); apply: cubical_clamp_id; rewrite -ler_norml normrM.
    rewrite normfV (gtr0_norm (lt_le_trans _ hl2)) ?divr_gt0 //.
    rewrite ler_pdivrMr ?(lt_le_trans _ hl2) ?divr_gt0 // mul1r hb.
    by move: hlt; rewrite /b /q /= -hk=> /ltW.
  - congr (_ + _); rewrite -(cubical_sg_shift (hhc i)).
    apply: cubical_clamp_sg; first lra.
    rewrite hb; case: (eqVneq i k)=> [->|hik]; first by rewrite /q hk.
    have hgt : l < `|c i|.
      by rewrite lt_neqAle eq_sym hne // leNgt hS.
    by have := (hcmp i hik).2 hgt; rewrite /b /q /= -hk=> /ltW.
have hN0 : NX (0 : X) < dl / 2.
  by rewrite (inner_norm0 (@euclidean_inner_productP R n)) divr_gt0.
have hs0 i : sigma m x i = z i + (if S i then c i / l else Num.sg (c i)).
  have [_ _ h0] := hloc 0 hN0.
  by move: (h0 i); rewrite addr0 /q !ffunE mulr0 !addr0.
pose L := hom_of_linear (cubical_retraction_derivative S k c l).
have hL h i : L h i = if S i
    then h i / l - c i * (Num.sg (c k) * h k) / l ^+ 2 else 0.
  by rewrite hom_of_linearE ffunE.
have hrem h : NX h < dl / 2 -> forall i,
    `|(sigma m (x + h) - sigma m x - L h) i| <= 4 * NX h ^+ 2 / l ^+ 2.
  move=> hN i; have [hu hl2 hs] := hloc h hN.
  have hNn : 0 <= NX h := inner_norm_nonnegative _ h.
  rewrite !cubical_coordinate_subE hs hs0 hL.
  case: ifP=> hS; last first.
    rewrite subrr subr0 normr0; apply: divr_ge0; last exact: sqr_ge0.
    by apply: mulr_ge0=> //; exact: sqr_ge0.
  have hlq : 0 < l + q h by lra.
  have hci : `|c i| <= l by exact: ltW.
  have hhi : `|h i| <= NX h := euclidean_coordinate_norm_bound i h.
  have hq : `|q h| <= NX h.
    rewrite /q normrM; apply: le_trans (euclidean_coordinate_norm_bound k h).
    rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r=> //.
    by rewrite normr_sg; case: (c k != 0).
  have e : z i + (c i + h i) / (l + q h) - (z i + c i / l) -
      (h i / l - c i * (Num.sg (c k) * h k) / l ^+ 2) =
      q h * (c i * q h - h i * l) / (l ^+ 2 * (l + q h)).
    rewrite /q; field; rewrite ?gt_eqF //.
  rewrite e normrM normfV (gtr0_norm (mulr_gt0 (exprn_gt0 2 hl) hlq)).
  rewrite ler_pdivrMr ?mulr_gt0 ?exprn_gt0 //.
  have -> : 4 * NX h ^+ 2 / l ^+ 2 * (l ^+ 2 * (l + q h)) =
      NX h ^+ 2 * (4 * (l + q h)).
    by field; rewrite gt_eqF.
  apply: (@le_trans _ _ (NX h ^+ 2 * (2 * l))); last first.
    by apply: ler_wpM2l; [exact: sqr_ge0 | lra].
  rewrite normrM.
  have -> : NX h ^+ 2 * (2 * l) = NX h * (2 * l * NX h) by ring.
  apply: ler_pM; [exact: normr_ge0 | exact: normr_ge0 | exact: hq |].
  apply: le_trans (ler_normB _ _) _.
  rewrite (normrM (c i)) (normrM (h i)) (gtr0_norm hl).
  have -> : 2 * l * NX h = l * NX h + NX h * l by ring.
  apply: lerD; first by apply: ler_pM; rewrite ?normr_ge0.
  by apply: ler_wpM2r=> //; exact: ltW.
have hLb h : NX (L h) <= (1 + m%:R) / l * NX h.
  have hNn : 0 <= NX h := inner_norm_nonnegative _ h.
  pose v1 : X := [ffun i => if S i then h i / l else 0].
  pose v2 : X := [ffun i => if S i
    then c i * (Num.sg (c k) * h k) / l ^+ 2 else 0].
  have -> : L h = v1 - v2.
    apply/ffunP=> i; rewrite hL !ffunE; case: (S i)=> //.
    by rewrite subr0.
  apply: le_trans (inner_norm_triangle _ v1 (- v2)) _.
  rewrite (inner_normN (@euclidean_inner_productP R n)).
  have h1 : NX v1 <= NX h / l.
    have -> : NX h / l = NX (l^-1 *: h).
      by rewrite inner_normZ gtr0_norm ?invr_gt0 // mulrC.
    apply: euclidean_coordinatewise_norm_bound=> i; rewrite !ffunE.
    case: (S i); last by rewrite normr0 normr_ge0.
    by rewrite mulrC.
  have h2 : NX v2 <= m%:R * (NX h / l).
    apply: (@le_trans _ _ (#|S|%:R * (NX h / l))); last first.
      by apply: ler_wpM2r; [rewrite divr_ge0 // ltW | rewrite ler_nat].
    apply: cubical_support_norm_bound=> [|i|i].
    - by rewrite divr_ge0 // ltW.
    - rewrite ffunE; case: ifP=> hS; last by rewrite normr0 divr_ge0 // ltW.
      have hci : `|c i| <= l by exact: ltW.
      have hq : `|Num.sg (c k) * h k| <= NX h.
        rewrite normrM.
        apply: le_trans (euclidean_coordinate_norm_bound k h).
        rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r=> //.
        by rewrite normr_sg; case: (c k != 0).
      rewrite normrM normfV normrM (gtr0_norm (exprn_gt0 2 hl)).
      rewrite ler_pdivrMr ?exprn_gt0 //.
      have -> : NX h / l * l ^+ 2 = l * NX h by field; rewrite gt_eqF.
      by apply: ler_pM; rewrite ?normr_ge0.
    - by move/negbTE=> hS; rewrite ffunE hS.
  have -> : (1 + m%:R) / l * NX h = NX h / l + m%:R * (NX h / l) by ring.
  exact: lerD h1 h2.
exists L; split; last exact: hLb.
constructor.
- exists (dl / 2); split; first by rewrite divr_gt0.
  by move=> h hN; have [hu hl2 _] := hloc h hN; rewrite /= hu; lra.
- exists ((1 + m%:R) / l); split; last exact: hLb.
  by rewrite divr_ge0 ?addr_ge0 ?ler0n // ltW.
- move=> e he.
  have hsq := sqrtr_ge0 (n%:R : R).
  pose K := 4 * (Num.sqrt n%:R + 1) / l ^+ 2.
  have hK : 0 < K by rewrite /K divr_gt0 ?exprn_gt0 //; lra.
  have hd2 : 0 < dl / 2 by rewrite divr_gt0.
  have heK : 0 < e / K by rewrite divr_gt0.
  exists (Num.min (dl / 2) (e / K)); split; first by rewrite lt_min hd2 heK.
  move=> h _; rewrite lt_min=> /andP [hN1 hN2].
  have hNn : 0 <= NX h := inner_norm_nonnegative _ h.
  apply: le_trans (euclidean_coordinate_cube_norm_bound _ (hrem h hN1)) _.
    apply: divr_ge0; last exact: sqr_ge0.
    by apply: mulr_ge0; [lra | exact: sqr_ge0].
  have hKN : K * NX h <= e.
    by rewrite mulrC -ler_pdivlMr //; exact: ltW.
  apply: (@le_trans _ _ (K * NX h ^+ 2)).
    have -> : Num.sqrt n%:R * (4 * NX h ^+ 2 / l ^+ 2) =
        (NX h ^+ 2 / l ^+ 2) * (4 * Num.sqrt n%:R) by ring.
    have -> : K * NX h ^+ 2 =
        (NX h ^+ 2 / l ^+ 2) * (4 * (Num.sqrt n%:R + 1)) by rewrite /K; ring.
    by apply: ler_wpM2l; [rewrite divr_ge0 ?sqr_ge0 | lra].
  by rewrite expr2 mulrA; apply: ler_wpM2r.
Qed.

(** Source for [federer_4_2_6_retraction_differential]: "||D sigma_m(x)||
    <= (1 + m)/u_m(x) for L^n almost all x in R^n", Federer 4.2.6,
    p. 404; m <= n, sigma_m considered on its domain R^n ~ W''_(n-m-1)
    = {u_m > 0}. *)
Theorem federer_4_2_6_retraction_differential m : (m <= n)%N ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R n)
    [set x | exists L : Hom X X,
      has_norm_differential NX NX [set y | 0 < u m y] (sigma m) x L /\
      euclidean_operator_norm L <= (1 + m%:R) / u m x].
Proof.
move=> hmn; have hmeas := euclidean_lebesgue_is_measure R n.
apply: (measure_almost_everywhere_mono hmeas _
  (cubical_generic_point_almost R n))=> x hx.
case: (ltnP m n)=> hm.
  have [L [hL hb]] := cubical_retraction_differential_generic hm hx.
  exists L; split=> //; apply: hom_operator_norm_least=> [|h]; last exact: hb.
  have hu : 0 < u m x.
    have [[r [hr hr']] _ _] := hL.
    have := hr' 0; rewrite addr0; apply.
    by rewrite (inner_norm0 (@euclidean_inner_productP R n)).
  by rewrite divr_ge0 ?addr_ge0 ?ler0n // ltW.
have em : m = n by apply/eqP; rewrite eqn_leq hmn hm.
rewrite em.
have hid y : sigma n y = y.
  have hsk : cubical_skeleton n n y by rewrite federer_4_2_5_skeleton /= subnn.
  by have [_ ->] := federer_4_2_6_skeleton_fixed (leqnn n) hsk.
have hun y : u n y = 1 := cubical_retraction_weight_full y.
exists (hom_of_linear (@idfun X)); split.
  constructor.
  - by exists 1; split=> // h _; rewrite /= hun.
  - by exists 1; split=> // h; rewrite hom_of_linearE mul1r.
  - move=> e he; exists 1; split=> // h _ _.
    rewrite !hid hom_of_linearE /= addrAC addrK subrr.
    rewrite (inner_norm0 (@euclidean_inner_productP R n)).
    by apply: mulr_ge0; [exact: ltW | exact: inner_norm_nonnegative].
apply: hom_operator_norm_least=> [|h]; rewrite hun divr1.
  by rewrite addr_ge0 ?ler0n.
rewrite hom_of_linearE /= -[X in X <= _]mul1r.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
by rewrite lerDl ler0n.
Qed.

End CubicalRetractionDifferential.
