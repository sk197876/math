(** Federer (1969), 5.2.15, pp. 556–558, with 3.1.11, pp. 219–223:
    the passage from the partials D_i g to D g in the regularity
    induction. If g is of class one on U and each D_i g is of class j
    on U, then g is of class j + 1; if in addition D^j (D_i g)
    satisfies a Hölder condition on every compact subset of U for every
    i, then so does D^(j+1) g, since every coordinate value of
    D^(j+1) g is a coordinate value of some D^j (D_i g). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormClassOneUP NormClassHigherUP NormRegularity
  NormHigherDifferentialUP NormHigherDifferential ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormIteratedDirectionalUP NormIteratedDirectionalLaws
  NormHigherMultiPartialUP NormHigherCoordinateReconstruction
  MultiPartialOrderedIdentification SymmetricMultiIndices SymmetricIndexBounds
  SymmetricMonomials SymmetricExponentWords NormClassHigherFromDerivative
  NormRegularityLinearMaps NormRegularityFiniteSum NormRegularityOperations
  NormClassHigherDerivative ContinuousMultilinearEvaluationBound
  PartialFunctionExtensionSealed InnerMetric RealPower HolderConstant
  SobolevHilbertDifferential EllipticDifferentialHilbertInner
  EuclideanStiefelInnerSplitting HolderLocalCompact RegularityStatement
  RegularityJetPartials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityJetRecursion.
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
Local Notation Dp := (regularity_partial hC).
Local Notation T := (inner_metric_space hX).
Local Notation J := (regularity_jet hC).
Local Notation len j z := (@regularity_jet_length R m W C hC j z).

(** Source for [regularity_class_succ]: Federer 5.2.15, p. 558, with
    3.1.11, pp. 220–223: if g is of class one on U and D_i g is of class
    j on U for every i, then g is of class j + 1 on U. Here
    Dg(x) = sum_alpha L_alpha(D^alpha g(x)) with bounded linear L_alpha
    and |alpha| = 1, and D^alpha g = D_i g for the index i of alpha. *)
Theorem regularity_class_succ (U : set X) (g : X -> W) j :
  norm_class GX GW U g 1 ->
  (forall i, norm_class GX GW U (Dp U g [:: i]) j) ->
  norm_class GX GW U g j.+1.
Proof.
move=> hg1 hDi.
have hZ1 : is_real_norm (ZN 1%N) :=
  continuous_multilinear_norm_is_norm GW (hZ 1%N).
have [L [hLb hrec]] :=
  @norm_higher_coordinate_reconstruction_exists R m W NW GW Z ev ZN hZ 1.
pose nu (alpha : symmetric_indices m 1) :=
  symmetric_monomial_word idfun (symmetric_indices_unbound alpha).
have hSize alpha : size (nu alpha) = 1%N.
  by rewrite /nu symmetric_monomial_word_size symmetric_indices_unbound_degree.
have hCount alpha i :
    count_mem i (nu alpha) = symmetric_indices_unbound alpha i.
  have h := congr1 (fun a : symmetric_multi_index m => a i)
    (symmetric_exponent_word_count_monomial (symmetric_indices_unbound alpha)).
  by rewrite /symmetric_exponent_word_count ffunE in h.
pose G' x := \sum_alpha L alpha (Dp U g (nu alpha) x).
have hG' x : U x -> has_norm_higher_differential NX ev ZN U g 1 x (G' x).
  move=> hx.
  have hz := regularity_jet_actual hg1 hx.
  suff -> : G' x = regularity_jet hC U g 1 x by [].
  pose c alpha := ev 1%N (norm_multi_partial_arguments R alpha)
    (regularity_jet hC U g 1 x).
  have hc alpha : has_norm_multi_partial NX ev ZN U g alpha x (c alpha).
    by exists (regularity_jet hC U g 1 x).
  rewrite (hrec U g x _ c hz hc); apply: eq_bigr => alpha _.
  congr (L alpha _); apply: regularity_partial_value.
  exact: (@norm_multi_partial_to_ordered R m W NW GW Z ev ZN hZ U g 1 alpha
    (nu alpha) x _ (hSize alpha) (hCount alpha) (hc alpha)).
have hint x : U x -> norm_domain_interior NX U x := fun hx => (hg1.1 x hx).1.
have hcl : norm_class GX hZ1 U G' j.
  apply: norm_class_finite_sum => // alpha.
  apply: (@norm_class_postcompose_linear R X W (Z 1%N) NX NW (ZN 1%N) GX GW
    hZ1 U _ (L alpha) j (hLb alpha)).
  by have := hSize alpha; case: (nu alpha) => [|i [|]] // _; exact: hDi i.
have h := @norm_class_higher_from_derivative_field R 1 j X W NX NW GX GW
  Z ev ZN hZ _ _ _
  (fun i => @ContinuousMultilinear.laws R i X (Z 1%N) NX (ZN 1%N) GX hZ1)
  U g G' hg1.1 hG' hcl.
by rewrite add1n in h.
Qed.

(** Source for [regularity_hom_valueB]: a member of Hom(V, W) is
    linear, Federer 1.1.1, p. 9 (supporting identity). *)
Lemma regularity_hom_valueB (V V' : lmodType R) (f : Hom V V') x y :
  f (x - y) = f x - f y.
Proof. by rewrite -!hom_as_linearE raddfB. Qed.

(** Source for [regularity_jet_length_sq]: the Hilbert norm of 1.10.6,
    p. 49, as in 5.2.1, p. 532: its square is (j!)^-1 times the sum of
    the squared values on the coordinate words. *)
Lemma regularity_jet_length_sq j (z : Z j) :
  len j z ^+ 2 = (j`!)%:R^-1 *
    \sum_(s : {ffun 'I_j -> 'I_m}) NW (ev j [ffun l => e (s l)] z) ^+ 2.
Proof.
rewrite /regularity_jet_length /sobolev_hilbert_differential_length.
rewrite sqr_sqrtr // mulr_ge0 // ?invr_ge0 ?ler0n //.
by apply: sumr_ge0 => s _; exact: sqr_ge0.
Qed.

(** Source for [regularity_jet_length_value]: Federer 1.10.6, p. 49:
    one coordinate value of z is bounded by sqrt(j!) times the Hilbert
    norm of z. *)
Lemma regularity_jet_length_value j (z : Z j) (t : {ffun 'I_j -> 'I_m}) :
  NW (ev j [ffun l => e (t l)] z) ^+ 2 <= (j`!)%:R * len j z ^+ 2.
Proof.
have hF : (j`!)%:R != 0 :> R by rewrite pnatr_eq0 -lt0n fact_gt0.
rewrite regularity_jet_length_sq mulrA mulfV // mul1r.
rewrite (bigD1 t) //= lerDl; apply: sumr_ge0 => s _; exact: sqr_ge0.
Qed.

(** Source for [regularity_holder_succ]: Federer 5.2.15, p. 558, the
    Hölder condition for D^(j+1) g from those for D^j (D_i g): the
    value of D^(j+1) g(x) on (e_(s_1), ..., e_(s_(j+1))) is the value of
    D^j (D_i g)(x) on (e_(s_1), ..., e_(s_j)) with i = s_(j+1). *)
Theorem regularity_holder_succ (U : set X) (g : X -> W) j delta :
  norm_class GX GW U g 1 ->
  (forall i, is_holder_jet_class hC U (Dp U g [:: i]) j delta) ->
  is_holder_jet_class hC U g j.+1 delta.
Proof.
move=> hg1 hDi.
have hcl := regularity_class_succ hg1 (fun i => (hDi i).1).
split=> //.
have [H [hH [hLen _]]] := @elliptic_differential_hilbert_inner_exists R X W
  (Z j.+1) (@euclidean_inner_product R m) C hX hC m j.+1 e
  (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)
  (ev j.+1) (ZN j.+1) (hZ j.+1).
exists H, hH; split=> // K hK hKU.
pose Ji i := J U (Dp U g [:: i]) j.
have hb i : exists c, 0 <= c /\ forall x y, K x -> K y ->
    len j (Ji i x - Ji i y) <= c * real_power (mdist x y) delta.
  have [_ [Bi [hBi [hLi hHi]]]] := hDi i.
  have [c [hc0 hc]] := holder_bound_of_constant (hHi K hK hKU).
  exists c; split=> // x y hx hy.
  by rewrite -hLi; exact: hc x y hx hy.
have [c hc] := choice hb.
pose S := \sum_i c i.
have hS0 : 0 <= S by apply: sumr_ge0 => i _; exact: (hc i).1.
have hcS i : c i <= S.
  rewrite /S (bigD1 i) //= lerDl.
  by apply: sumr_ge0 => l _; exact: (hc l).1.
pose N := ((m ^ j.+1)%N%:R : R).
have hN0 : 0 <= N by rewrite ler0n.
suff hB : is_holder_bound K (J U g j.+1 : T -> inner_metric_space hH) delta
    (Num.sqrt N * S).
  exact: le_lt_trans (holder_constant_least_finite hB) (ltry _).
split; first by rewrite mulr_ge0 // sqrtr_ge0.
move=> x y hx hy.
rewrite inner_metric_distanceE hLen.
have hd0 : 0 <= real_power (mdist x y) delta := real_power_nonnegative _ _.
set d := real_power (mdist x y) delta.
pose F := ((j`!)%N%:R : R).
pose F1 := (((j.+1)`!)%N%:R : R).
pose Q := (S * d) ^+ 2.
have hQ0 : 0 <= Q by exact: sqr_ge0.
have hterm (s : {ffun 'I_j.+1 -> 'I_m}) :
    NW (ev j.+1 [ffun l => e (s l)] (J U g j.+1 x - J U g j.+1 y)) ^+ 2
      <= F * Q.
  pose i := s ord_max.
  pose t := [ffun l : 'I_j => s (widen_ord (leqnSn j) l)].
  have hw : [seq s l | l <- enum 'I_j.+1] =
      rcons [seq t l | l <- enum 'I_j] i.
    rewrite enum_ordSr map_rcons -map_comp; congr rcons.
    by apply: eq_map => l /=; rewrite ffunE.
  have hcl' : norm_class GX GW U g (size [seq t l | l <- enum 'I_j]).+1.
    by rewrite size_map size_enum_ord.
  have hv z : U z -> ev j.+1 [ffun l => e (s l)] (J U g j.+1 z) =
      ev j [ffun l => e (t l)] (Ji i z).
    move=> hz.
    rewrite -(@regularity_partial_word R m W C hC U g j.+1 s z hcl hz) hw.
    rewrite -(@regularity_partial_rcons R m W C hC U g _ i z hcl' hz).
    exact: (@regularity_partial_word R m W C hC U (Dp U g [:: i]) j t z
      (hDi i).1 hz).
  rewrite regularity_hom_valueB (hv x (hKU x hx)) (hv y (hKU y hy)).
  rewrite -regularity_hom_valueB.
  apply: le_trans (regularity_jet_length_value _ _) _.
  apply: ler_wpM2l; first exact: ler0n.
  have hl0 : 0 <= len j (Ji i x - Ji i y) by exact: sqrtr_ge0.
  have hl : len j (Ji i x - Ji i y) <= S * d.
    apply: le_trans ((hc i).2 x y hx hy) _.
    by apply: ler_wpM2r => //; exact: hcS.
  by rewrite /Q !expr2; apply: ler_pM.
have hF1 : F1 != 0 by rewrite pnatr_eq0 -lt0n fact_gt0.
have hFF : F <= F1 by rewrite ler_nat factS leq_pmull.
have hsum : \sum_(s : {ffun 'I_j.+1 -> 'I_m})
    NW (ev j.+1 [ffun l => e (s l)] (J U g j.+1 x - J U g j.+1 y)) ^+ 2
      <= F1 * (N * Q).
  apply: le_trans (ler_sum _ (fun s _ => hterm s)) _.
  rewrite sumr_const card_ffun !card_ord -mulr_natr -/N.
  rewrite -mulrA [Q * N]mulrC.
  by apply: ler_wpM2r; [exact: mulr_ge0|].
have -> : Num.sqrt N * S * d = Num.sqrt (N * Q).
  by rewrite sqrtrM // /Q sqrtr_sqr ger0_norm ?mulr_ge0 // mulrA.
rewrite ler_sqrt; last by apply: mulr_ge0.
rewrite -/F1.
apply: le_trans (ler_wpM2l _ hsum) _; first by rewrite invr_ge0 ler0n.
by rewrite mulKf.
Qed.

(** Source for [regularity_class_partial]: Federer 3.1.11, pp. 220–223:
    if g is of class j + 1 on U, then D_i g = <e_i, Dg> is of class j
    on U. *)
Theorem regularity_class_partial (U : set X) (g : X -> W) j i :
  norm_class GX GW U g j.+1 -> norm_class GX GW U (Dp U g [:: i]) j.
Proof.
move=> hg.
have hZ1 : is_real_norm (ZN 1%N) :=
  continuous_multilinear_norm_is_norm GW (hZ 1%N).
have hg1 := norm_class_lower (isT : (1 <= j.+1)%N) hg.
have hg' : norm_class GX GW U g (1 + j) by rewrite add1n.
have hG := @norm_class_higher_derivative_field R 1 j X W NX NW GX GW
  Z ev ZN hZ _ _ _
  (fun i => @ContinuousMultilinear.laws R i X (Z 1%N) NX (ZN 1%N) GX hZ1)
  U g (J U g 1) hg' (fun x hx => regularity_jet_actual hg1 hx).
pose u := [ffun l : 'I_1 => e i].
have hM : norm_bounded_linear (ZN 1%N) NW (ev 1%N u) :=
  @continuous_multilinear_evaluation_bounded R 1 X W (Z 1%N) NX NW GX
    (ev 1%N) (ZN 1%N) (hZ 1%N) u.
have h := @norm_class_postcompose_linear R X (Z 1%N) W NX (ZN 1%N) NW GX hZ1
  GW U (J U g 1) (ev 1%N u) j hM hG.
apply: norm_class_domain_agreement _ h => x hx.
have hw : [seq [ffun _ : 'I_1 => i] l | l <- enum 'I_1] = [:: i].
  by rewrite enum_ordSl enum_ord0 /= ffunE.
have hu : [ffun l => e ([ffun _ : 'I_1 => i] l)] = u.
  by apply/ffunP => l; rewrite !ffunE.
by rewrite -hu -(@regularity_partial_word R m W C hC U g 1 [ffun _ => i] x
  hg1 hx) hw.
Qed.

(** Source for [regularity_jet_word_rcons]: Federer 3.1.11, p. 223:
    for g of class j + 1 on U,
    D^(j+1) g(z)(e_(s_1), ..., e_(s_(j+1))) =
    D^j (D_i g)(z)(e_(s_1), ..., e_(s_j)) with i = s_(j+1). *)
Lemma regularity_jet_word_rcons (U : set X) (g : X -> W) j
    (s : {ffun 'I_j.+1 -> 'I_m}) z :
  norm_class GX GW U g j.+1 -> U z ->
  ev j.+1 [ffun l => e (s l)] (J U g j.+1 z) =
    ev j [ffun l => e (s (widen_ord (leqnSn j) l))]
      (J U (Dp U g [:: s ord_max]) j z).
Proof.
move=> hcl hz.
pose i := s ord_max.
pose t := [ffun l : 'I_j => s (widen_ord (leqnSn j) l)].
have hw : [seq s l | l <- enum 'I_j.+1] =
    rcons [seq t l | l <- enum 'I_j] i.
  rewrite enum_ordSr map_rcons -map_comp; congr rcons.
  by apply: eq_map => l /=; rewrite ffunE.
have hcl' : norm_class GX GW U g (size [seq t l | l <- enum 'I_j]).+1.
  by rewrite size_map size_enum_ord.
have hci := regularity_class_partial i hcl.
rewrite -(@regularity_partial_word R m W C hC U g j.+1 s z hcl hz) hw.
rewrite -(@regularity_partial_rcons R m W C hC U g _ i z hcl' hz).
rewrite (@regularity_partial_word R m W C hC U (Dp U g [:: i]) j t z hci hz).
have -> : [ffun l => e (t l)] = [ffun l => e (s (widen_ord (leqnSn j) l))].
  by apply/ffunP => l; rewrite !ffunE.
by [].
Qed.

(** Source for [regularity_holder_partial]: Federer 5.2.15, p. 558,
    with 3.1.11, p. 223: if g is of class j + 1 on U and D^(j+1) g
    satisfies a Hölder condition on every compact subset of U, then so
    does D^j (D_i g); every coordinate value of D^j (D_i g)(x) is one of
    D^(j+1) g(x), whence |D^j (D_i g)| <= sqrt(j + 1) |D^(j+1) g| for
    the Hilbert norms. *)
Theorem regularity_holder_partial (U : set X) (g : X -> W) j delta i :
  is_holder_jet_class hC U g j.+1 delta ->
  is_holder_jet_class hC U (Dp U g [:: i]) j delta.
Proof.
move=> [hcl [B [hB [hLB hHB]]]].
have hci := regularity_class_partial i hcl.
split=> //.
have [H [hH [hLen _]]] := @elliptic_differential_hilbert_inner_exists R X W
  (Z j) (@euclidean_inner_product R m) C hX hC m j e
  (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)
  (ev j) (ZN j) (hZ j).
exists H, hH; split=> // K hK hKU.
have [c [hc0 hc]] := holder_bound_of_constant (hHB K hK hKU).
pose c' := Num.sqrt (j.+1)%:R * c.
suff hb : is_holder_bound K
    (J U (Dp U g [:: i]) j : T -> inner_metric_space hH) delta c'.
  exact: le_lt_trans (holder_constant_least_finite hb) (ltry _).
split; first by rewrite mulr_ge0 // sqrtr_ge0.
move=> x y hx hy.
rewrite inner_metric_distanceE hLen.
have h1 : len j.+1 (J U g j.+1 x - J U g j.+1 y) <=
    c * real_power (mdist x y) delta.
  by rewrite -hLB; exact: hc x y hx hy.
set D := J U g j.+1 x - J U g j.+1 y.
set Di := J U (Dp U g [:: i]) j x - J U (Dp U g [:: i]) j y.
pose phi (t : {ffun 'I_j -> 'I_m}) : {ffun 'I_j.+1 -> 'I_m} :=
  [ffun l => if unlift ord_max l is Some l' then t l' else i].
have hwl (l : 'I_j) : widen_ord (leqnSn j) l = lift ord_max l.
  by apply: ord_inj; rewrite lift_max.
have hphimax t : phi t ord_max = i by rewrite ffunE unlift_none.
have hphiw t l : phi t (widen_ord (leqnSn j) l) = t l.
  by rewrite ffunE hwl liftK.
have hinj : injective phi.
  move=> t1 t2 h12; apply/ffunP => l.
  by rewrite -(hphiw t1) -(hphiw t2) h12.
have hval (t : {ffun 'I_j -> 'I_m}) :
    NW (ev j [ffun l => e (t l)] Di) =
    NW (ev j.+1 [ffun l => e (phi t l)] D).
  rewrite /D /Di !regularity_hom_valueB.
  rewrite (regularity_jet_word_rcons (phi t) hcl (hKU x hx)).
  rewrite (regularity_jet_word_rcons (phi t) hcl (hKU y hy)) hphimax.
  have -> : [ffun l => e (phi t (widen_ord (leqnSn j) l))] =
      [ffun l => e (t l)].
    by apply/ffunP => l; rewrite !ffunE hwl liftK.
  by [].
pose f (s : {ffun 'I_j.+1 -> 'I_m}) := NW (ev j.+1 [ffun l => e (s l)] D) ^+ 2.
have hf0 s : 0 <= f s by exact: sqr_ge0.
pose A := (finset.setT : {set {ffun 'I_j -> 'I_m}}).
have hinjA : {in A &, injective phi} by move=> t1 t2 _ _; exact: hinj.
have hsum : \sum_(t : {ffun 'I_j -> 'I_m}) f (phi t) <= \sum_s f s.
  have e1 : \sum_(t : {ffun 'I_j -> 'I_m}) f (phi t) =
      \sum_(t in A) f (phi t).
    by apply: eq_bigl => t; rewrite /A finset.in_setT.
  rewrite e1 -(big_imset f hinjA) big_mkcond /=.
  by apply: ler_sum => s _; case: ifP => // _; exact: hf0.
have hF : (j`!)%:R != 0 :> R by rewrite pnatr_eq0 -lt0n fact_gt0.
have hsq : len j Di ^+ 2 <= (j.+1)%:R * len j.+1 D ^+ 2.
  rewrite !regularity_jet_length_sq.
  under eq_bigr do rewrite hval.
  rewrite factS natrM invfM !mulrA mulfV ?mul1r; last by rewrite pnatr_eq0.
  by apply: ler_wpM2l; [rewrite invr_ge0 ler0n|exact: hsum].
have hl0 : 0 <= len j.+1 D by exact: sqrtr_ge0.
have hli0 : 0 <= len j Di by exact: sqrtr_ge0.
have h2 : len j Di <= Num.sqrt (j.+1)%:R * len j.+1 D.
  rewrite -(ger0_norm hli0) -sqrtr_sqr -[len j.+1 D](ger0_norm hl0).
  by rewrite -sqrtr_sqr -sqrtrM ?ler0n // ler_sqrt // mulr_ge0 ?ler0n ?sqr_ge0.
apply: le_trans h2 _; rewrite /c' -mulrA.
by apply: ler_wpM2l; [exact: sqrtr_ge0|exact: h1].
Qed.

(** Source for [regularity_holder_jet_class_succ]: Federer 5.2.15,
    pp. 556–558, the recursion of conclusion (7) along the induction:
    g satisfies (7) with j + 1 if and only if g is of class one and
    each D_i g satisfies (7) with j. *)
Theorem regularity_holder_jet_class_succ (U : set X) (g : X -> W) j delta :
  is_holder_jet_class hC U g j.+1 delta <->
    norm_class GX GW U g 1 /\
    forall i, is_holder_jet_class hC U (Dp U g [:: i]) j delta.
Proof.
split; last by move=> [hg1 hDi]; exact: regularity_holder_succ.
move=> h; split; last by move=> i; exact: regularity_holder_partial.
exact: norm_class_lower (isT : (1 <= j.+1)%N) h.1.
Qed.
End RegularityJetRecursion.
