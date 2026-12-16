/* Filter parent codes by the proved closed bounds on the sum of neighboring degrees. */
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
void require(bool b){ if(!b)throw runtime_error("invalid code"); }
int main(int argc,char**argv){
 require(argc==3);
 string s;
 ifstream in(argv[1]);
 ofstream out(argv[2]);
 require(bool(in)&&bool(out));
 int nd=0,passed=0;
 int tlo[]={0,0,0,0,7,6,0,7},thi[]={0,0,0,0,99,12,12,10};
 while(getline(in,s)){
  array<array<int,7>,27> adj;
  int deg[27],m=0;
  size_t p=0;
  for(int i=0;i<27;i++){
   require(p<s.size());
   deg[i]=s[p++]-'A';
   require(deg[i]>=4&&deg[i]<=7&&p+deg[i]<=s.size());
   m+=deg[i];
   for(int a=0;a<deg[i];a++){
    int j=s[p++]-'a';require(j>=0&&j<27);
    adj[i][a]=j;
   }
  }
  require(p==s.size()&&m==150);
  bool ok=true;
  nd++;
  for(int i=0;i<27;i++){
   int t=0;
   for(int a=0;a<deg[i];a++)t+=deg[adj[i][a]]-4;
   if(t<tlo[deg[i]]||t>thi[deg[i]])ok=false;
  }
  if(ok){passed++;out<<s<<'\n';}
 }
 require(in.eof()&&out.good());
 cout<<argv[1]<<" "<<nd<<" "<<passed<<endl;
}
