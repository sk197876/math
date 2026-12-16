(** MK2, Remark 5.2. The correction norm can be read from either
    the adjoint normal equation or the ratio of projected lengths. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerNormalization HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology AdjointUP AdjointLaws
  OperatorNorm OperatorNormUP OperatorNormAdjoint.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphCorrectionNorm.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP (@coordinate_basisP R n) m).

Theorem mk2_5_2_correction_norm (s : H) (q : Hom X Y) (j D : Hom Y X) (I : Hom Y Y)
    (A : H) (Dstar : Hom X Y) :
  proj s -> s = hom_comp j q -> cancel j q ->
  cancel I (hom_comp q D) -> cancel (hom_comp q D) I ->
  is_adjoint B P (hom_as_linear D) (hom_as_linear Dstar) ->
  let L := hom_comp (Id-s) (hom_comp D (hom_comp I q)) in
  is_adjoint P P (hom_as_linear L) (hom_as_linear A) ->
  [ /\ ON L = ON A,
    (ON L)%:E = ereal_sup [set r | r = 0%E \/
      exists z w, s z = z /\ s w = 0 /\ N w = 1 /\ Dstar z = Dstar w /\ r = (N z)%:E] &
    (ON L)%:E = ereal_sup [set r | r = 0%E \/
      exists u, u!=0 /\ r = (N ((Id-s) (D u))/N (s (D u)))%:E] ].
Proof.
move=> hs hS hjq hRight hLeft hAdjD L hAdjL.
have hSS := orthogonal_projector_idempotent hs.
have hSym := orthogonal_projector_symmetric hs.
have hSNorm := @allard_projector_nonexpansion R n s hSS hSym.
have hQ z : q (s z) = q z by rewrite hS hom_compE hjq.
have hPerp z : (Id-s) z = z-s z by rewrite (linB (hom_eval_linear _)) hom_of_linearE.
have hSL z : s (L z) = 0.
  by rewrite /L !hom_compE hPerp (linB (hom_linear s)) hSS subrr.
have hLS z : L (s z) = L z by rewrite /L !hom_compE hQ.
have hLD u : L (D u) = (Id-s) (D u).
  by rewrite /L !hom_compE -[q (D u)]hom_compE hLeft.
have hSD z : s (D (I (q z))) = s z.
  by rewrite hS !hom_compE -[q (D (I (q z)))]hom_compE hRight.
have hPair u z : P u (A z) = P (L u) z := hAdjL u z.
have hDP u z : B u (Dstar z) = P (D u) z := hAdjD u z.
have hAL z : s (A z) = A z.
  apply: (inner_vectors_ext hP)=> w.
  by rewrite -hSym !hPair hLS.
have hAP z : A ((Id-s) z) = A z.
  apply: (inner_vectors_ext hP)=> w.
  by rewrite !hPair hPerp (bilBr (inner_bilinear hP)) -hSym hSL (bil0l (inner_bilinear hP)) subr0.
have hAD z (hz : s z = 0) : Dstar (A z) = Dstar z.
  apply: (@inner_vectors_ext R Y B (@euclidean_inner_productP R m))=> w.
  by rewrite !hDP hPair hLD hPerp (bilBl (inner_bilinear hP)) hSym hz (bil0r (inner_bilinear hP)) subr0.
have hUni w z (hz : s z = z) (hw : s w = 0) (hEq : Dstar z = Dstar w) : z = A w.
  apply: (inner_vectors_ext hP)=> v.
  have he := congr1 (fun t=>B (I (q v)) t) (eq_trans hEq (esym (hAD w hw))).
  have hLeftP : P (s (D (I (q v)))) z = P (D (I (q v))) z by rewrite hSym hz.
  have hRightP : P (s (D (I (q v)))) (A w) = P (D (I (q v))) (A w) by rewrite hSym hAL.
  rewrite !hDP -hLeftP -hRightP !hSD !hSym hz hAL in he.
  exact he.
have hOL := @linear_operator_normP R X X P P hP hP n _ (@coordinate_basisP R n) (hom_as_linear L).
have hOA := @linear_operator_normP R X X P P hP hP n _ (@coordinate_basisP R n) (hom_as_linear A).
have hEq : ON L = ON A := operator_norm_adjoint_equal hAdjL hOL hOA.
have hN0 : 0<=ON L := hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) L.
have hBound (F : H) z : N (F z)<=ON F*N z :=
  @hom_operator_norm_bound R X X P P hP hP n _ (@coordinate_basisP R n) F z.
pose S1 := [set r : \bar R | r = 0%E \/
  exists z w, s z = z /\ s w = 0 /\ N w = 1 /\ Dstar z = Dstar w /\ r = (N z)%:E].
pose S2 := [set r : \bar R | r = 0%E \/
  exists u, u!=0 /\ r = (N ((Id-s) (D u))/N (s (D u)))%:E].
have hDen u (hu : u!=0) : 0<N (s (D u)).
  rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
  apply/eqP=> hZero.
  have he := congr1 (fun z=>I (q z)) hZero.
  change (I (q (s (D u))) = I (q 0)) in he.
  rewrite hQ -[q (D u)]hom_compE hLeft (lin0 (hom_linear q)) (lin0 (hom_linear I)) in he.
  by move: hu; rewrite he eqxx.
have hRatio u (hu : u!=0) : N ((Id-s) (D u))/N (s (D u))<=ON L.
  rewrite ler_pdivrMr ?hDen // -hLD -[L (D u)]hLS.
  exact: hBound.
split; first exact hEq.
- change ((ON L)%:E = ereal_sup S1); apply/eqP; rewrite eq_le; apply/andP; split.
  + apply: ereal_sup_ubound.
    case: (eqVneq (ON L) 0)=> [->|hPos]; first by left.
    have [v [hv hAtt]] := operator_norm_attained hOA.
    change (N (A v) = ON A) in hAtt.
    pose w := (Id-s) v.
    have hW : s w = 0 by rewrite /w hPerp (linB (hom_linear s)) hSS subrr.
    have hV : N (A w) = ON L by rewrite /w hAP hAtt -hEq.
    have hPos' : 0<ON L by rewrite lt_neqAle eq_sym hPos hN0.
    have hn0 : N w<=1 := le_trans (hSNorm v).2 hv.
    have hn1 := hBound A w.
    rewrite hV -hEq -{1}[ON L]mulr1 ler_pM2l // in hn1.
    have hn : N w = 1 by apply/eqP; rewrite eq_le hn0 hn1.
    right; exists (A w),w.
    split; first exact: hAL.
    split; first exact hW.
    split; first exact hn.
    split; first exact: hAD w hW.
    by rewrite hV.
  + apply: ge_ereal_sup=> value [->|[z [w [hz [hw [hn [he ->]]]]]]].
    * by rewrite -[0%E]/((0:R)%:E) lee_fin.
    * rewrite lee_fin (hUni w z hz hw he) hEq.
      by move: (hBound A w); rewrite hn mulr1.
- change ((ON L)%:E = ereal_sup S2); apply/eqP; rewrite eq_le; apply/andP; split.
  + apply: ereal_sup_ubound.
    case: (eqVneq (ON L) 0)=> [->|hPos]; first by left.
    have [v [hv hAtt]] := operator_norm_attained hOL.
    change (N (L v) = ON L) in hAtt.
    pose u := I (q v).
    have hSdu : s (D u) = s v := hSD v.
    have hNum : (Id-s) (D u) = L v by rewrite /u /L !hom_compE.
    have hu : u!=0.
      apply/eqP=> he.
      have hZ : (Id-s) (D u) = 0 by rewrite he (lin0 (hom_linear D)) (lin0 (hom_linear (Id-s))).
      by move: hPos; rewrite -hAtt -hNum hZ inner_norm0 eqxx.
    have hNp : 0<ON L by rewrite lt_neqAle eq_sym hPos hN0.
    have hU := hRatio u hu.
    have hLow : ON L<=N ((Id-s) (D u))/N (s (D u)).
      rewrite ler_pdivlMr ?hDen // hNum hAtt -{2}[ON L]mulr1 ler_wpM2l // hSdu.
      exact: le_trans (hSNorm v).1 hv.
    right; exists u; split=> //.
    congr (_%:E); by apply/eqP; rewrite eq_le hLow hU.
  + apply: ge_ereal_sup=> value [->|[u [hu ->]]].
    * by rewrite -[0%E]/((0:R)%:E) lee_fin.
    * rewrite lee_fin; exact: hRatio.
Qed.
End RegraphCorrectionNorm.
